import GeneralDeltaIP.Paper7.Display
import GeneralDeltaIP.HeightBound.Basic

/-! # Symmetric heights on a pinned signed copy factor

Both (1+x)/2 and (1−x)/2 lie in the unsigned positive box on the
specified support. Bounding both heights gives 2c+2, which leaves
room for the existing slightly larger local modification bound.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet

open Gain Terrain Matrix Finset
open private castKernel truncError from GeneralDeltaIP.HeightBound.Basic
open private pull valid realizes presents from GeneralDeltaIP.HeightCopies.Results

variable {n k c q : ℕ} {U : Matrix (Fin k) (Fin n) ℤ} {D : Atlas n} {J : Finset (Fin n)}

private theorem truncate_test (z b : Fin n → ℤ) (hb : ∀ i, 0 ≤ b i)
    {x : Fin n → ℝ} (box : Inside 0 (realGain b) x) {a d : ℝ}
    (value : realGain z ⬝ᵥ x = a-d) :
    Achieves z (realGain 0) (realGain b) ((truncate a : ℝ) - truncate d) := by
  obtain ⟨L,V,range⟩ := reading_interval z 0 b hb
  have zero : (L : ℝ) ≤ 0 ∧ 0 ≤ (V : ℝ) := by
    refine (range 0).mp ⟨0,?_,by simp⟩
    intro i
    simp [realGain,hb i]
  have orig : Achieves z (realGain 0) (realGain b) (a-d) := by
    refine ⟨x,fun i => ?_,value⟩
    simpa [realGain] using box i
  obtain ⟨lo,hi⟩ := (range _).mp orig
  refine (range _).mpr ⟨?_,truncate_diff zero.2 hi⟩
  have low := truncate_diff (k := -L) (by push_cast; linarith [zero.1])
    (show d - a ≤ ((-L : ℤ) : ℝ) by push_cast; linarith)
  rw [Int.cast_neg] at low
  linarith

private theorem positive (ok : D.Valid) (rep : D.Presents U univ)
    (lim : PackLimit U J c) {x : Fin n → ℝ} {p : D.V → ℝ}
    (supp : On J x) (box : Inside 0 1 x) (hx : D.Realizes x p) (v : D.V) :
    |p v| ≤ (c : ℝ) + 1 := by
  let b := fun i => if i ∈ J then (1:ℤ) else 0
  have hb (i) : 0 ≤ b i := by unfold b; split <;> simp
  have bx : Inside 0 (realGain b) x := by
    intro i
    by_cases hi : i ∈ J
    · simpa [realGain,b,hi] using box i
    · simp [realGain,b,hi,supp i hi]
  let t := fun v => (truncate (p v) : ℝ)
  have odd : D.Odd t := by
    intro v
    simp [t,hx.1 v,truncate_neg]
  have tests : D.Passes (realGain 0) (realGain b) t :=
    fun j => truncate_test (D.z j) b hb bx (a := p (D.left j)) (d := p (D.right j)) (hx.2 j)
  obtain ⟨y,inside,hy⟩ := ok.lattice 0 b t hb odd (fun _ => ⟨_,rfl⟩) tests
  have bits (i) : y i = 0 ∨ y i = 1 := by
    have h : 0 ≤ y i ∧ y i ≤ b i := inside i
    have he : b i ≤ 1 := by unfold b; split <;> simp
    omega
  obtain ⟨f,words,load⟩ := layers D ok y t bits hy (fun j => ⟨_,rfl⟩)
    v (truncate (p v)).natAbs (by simp [t])
  have size : (truncate (p v)).natAbs ≤ c := by
    apply lim _ f
    · intro j
      obtain ⟨bin,nz,reads⟩ := words j
      have on : On univ (realGain (f j)) := fun i hi => (hi (mem_univ _)).elim
      refine ⟨?_,bin,(castKernel U _).mp ((rep _ on).mpr reads),nz⟩
      intro i hi
      have zero : y i ≤ 0 := by simpa [b,hi] using (inside i).2
      have le := single_le_sum (f := fun j => f j i) (fun j _ =>
        show 0 ≤ f j i by have := (words j).1 i; omega) (mem_univ j)
      exact le_antisymm (le.trans ((load i).trans zero)) (by have := bin i; omega)
    intro i
    apply (load i).trans
    rcases bits i with e|e <;> simp [e]
  have le : |(truncate (p v) : ℝ)| ≤ (c : ℝ) := by
    simpa using (show ((truncate (p v)).natAbs : ℝ) ≤ (c : ℝ) from Nat.cast_le.mpr size)
  exact (truncError _).trans (add_le_add_left le _)

private theorem bound (ok : D.Valid) (rep : D.Presents U univ)
    (one : U *ᵥ (fun i => if i ∈ J then 1 else 0) = 0) (lim : PackLimit U J c) :
    D.Bounded J (2*c+2) := by
  intro x p supp box hx v
  let b := fun i => if i ∈ J then (1:ℤ) else 0
  have ker : realMatrix U *ᵥ realGain b = 0 := (castKernel U _).mpr one
  obtain ⟨q,hq⟩ := (rep _ (fun i hi => (hi (mem_univ _)).elim)).mp ker
  have both (s : ℝ) (hs : |s| = 1) : |(q v + s * p v)/2| ≤ (c : ℝ)+1 := by
    let y := (1/2 : ℝ) • (realGain b + s • x)
    let t := (1/2 : ℝ) • (q + s • p)
    have by' : Inside 0 1 y := by
      intro i
      by_cases hi : i ∈ J
      · have h := abs_le.mp (show |s * x i| ≤ 1 by rw [abs_mul,hs,one_mul]; exact box i)
        simp [y,realGain,b,hi]
        constructor <;> linarith
      · simp [y,realGain,b,hi,supp i hi]
    have ht : D.Realizes y t := by
      constructor
      · intro w
        simp only [t,Pi.smul_apply,Pi.add_apply,hq.1 w,hx.1 w,smul_eq_mul]
        ring
      intro j
      unfold y
      rw [Atlas.reads,dotProduct_smul,dotProduct_add,dotProduct_smul,
        ← Atlas.reads,← Atlas.reads,hq.2 j,hx.2 j]
      simp only [t,Atlas.value,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
    have sy : On J y := fun i hi => by simp [y,realGain,b,hi,supp i hi]
    have bd := positive ok rep lim sy by' ht v
    change |1/2 * (q v + s * p v)| ≤ _ at bd
    rwa [one_div,inv_mul_eq_div] at bd
  have pos := abs_le.mp (both 1 (by simp))
  have neg := abs_le.mp (both (-1) (by simp))
  rw [abs_le]
  push_cast
  constructor <;> linarith

theorem bounded {σ : Fin n → ℤ} (unit : ∀ i, |σ i| = 1)
    (fit : Fits (views q none) U) (one : U *ᵥ (fun i => if i ∈ J then 1 else 0) = 0)
    (lim : PackLimit U J c) :
    ∃ D : Atlas n, D.Valid ∧ D.Presents (signedCols U σ) J ∧ D.G.Pack univ q ∧
      D.Bounded J (2*c+2) := by
  obtain ⟨D,ok,pres,pack,_⟩ := view_of_fit fit
  refine ⟨pull D id σ,valid D id σ unit ok,
    fun x _ => presents D id σ pres x (by simp [On]),pack,?_⟩
  intro x p on box real
  apply bound ok pres one lim _ p _ _ ((realizes D id σ x p).mp real)
  · intro i hi
    simp [totals,on i hi]
  · intro i
    have hs : |(σ i : ℝ)| = 1 := by exact_mod_cast unit i
    simpa [totals,abs_mul,hs] using box i

end GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet
