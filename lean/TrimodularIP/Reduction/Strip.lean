import TrimodularIP.Reduction.Private
import TrimodularIP.Algorithm.Objective

/-!
# Interval strips as a single unit-box instance
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Circuits Finset
open scoped Classical

variable {ι κ : Type} {n r : ℕ}

structure Strip (ι : Type) (n : ℕ) where
  M : Matrix ι (Fin n) ℤ
  l : ι → ℤ
  k : ι → ℕ

namespace Strip

variable (S : Strip ι n) (p : Fin r → ι)

def Allows (y : Fin n → ℤ) : Prop :=
  ∀ i, S.l i ≤ (S.M *ᵥ y) i ∧ (S.M *ᵥ y) i ≤ S.l i + S.k i

def box : UnitBox (ι ⊕ Fin r) (n+r) where
  Q := splitMatrix S.M p
  a := Sum.elim (- S.l) 0
  fixed := {i | Sum.elim (fun j ↦ S.k j = 0) (fun _ ↦ False) i}

theorem admissible [Fintype ι] (hf : Full S.M) (hm : ∀ f, |orderedDet S.M f| ≤ 3) :
    (S.box p).Admissible := by
  refine ⟨split_full S.M p hf,fun f ↦ ?_⟩
  change |orderedDet (splitMatrix S.M p) f| ≤ 3
  by_cases he : orderedDet (splitMatrix S.M p) f = 0
  · rw [he,abs_zero]
    norm_num
  obtain ⟨g,hg⟩ := split_minor S.M he
  exact hg.trans_le (hm g)

theorem residual (y : Fin n → ℤ) (t : Fin r → ℤ) (i : ι) :
    (S.box p).bits (Fin.append y t) (.inl i) =
      (S.M *ᵥ y) i - S.l i - ∑ j ∈ group p i, t j := by
  simp only [UnitBox.bits,Pi.add_apply,box,Sum.elim_inl,Pi.neg_apply,
    mulVec,dotProduct,splitMatrix,of_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,ite_mul,zero_mul,neg_one_mul,
    group,← sum_filter,sum_neg_distrib]
  ring

theorem private_bit (y : Fin n → ℤ) (t : Fin r → ℤ) (j : Fin r) :
    (S.box p).bits (Fin.append y t) (.inr j) = t j := by
  simp only [UnitBox.bits,Pi.add_apply,box,Sum.elim_inr,Pi.zero_apply,
    mulVec,dotProduct,splitMatrix,of_apply]
  rw [Fin.sum_univ_add]
  simp [ite_mul]

theorem feasible_iff (y : Fin n → ℤ) (t : Fin r → ℤ) :
    (S.box p).Feasible (realVec (Fin.append y t)) ↔
      (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
      (∀ i, 0 ≤ (S.M *ᵥ y) i - S.l i - ∑ j ∈ group p i, t j ∧
        (S.M *ᵥ y) i - S.l i - ∑ j ∈ group p i, t j ≤ 1) ∧
      ∀ i, S.k i = 0 → (S.M *ᵥ y) i - S.l i - ∑ j ∈ group p i, t j = 0 := by
  simp only [UnitBox.Feasible,UnitBox.slack_bits,Sum.forall,residual,private_bit]
  have hm (i : ι) : Sum.inl i ∈ (S.box p).fixed ↔ S.k i = 0 := Iff.rfl
  have hn (j : Fin r) : Sum.inr j ∈ (S.box p).fixed ↔ False := Iff.rfl
  simp only [hm,hn,false_implies,implies_true,and_true]
  norm_cast
  tauto

theorem realize (hp : Private p S.k) {y} :
    S.Allows y ↔ ∃ t, (S.box p).Feasible (realVec (Fin.append y t)) := by
  let d := fun i ↦ (S.M *ᵥ y) i - S.l i
  constructor
  · intro h
    have hb (i : ι) : 0 ≤ d i ∧ d i ≤ S.k i := by
      have := h i
      dsimp [d]
      omega
    obtain ⟨t,ht⟩ := hp.fill hb
    exact ⟨t,(S.feasible_iff p y t).mpr ht⟩
  rintro ⟨t,ht⟩
  obtain ⟨hb,hc,hz⟩ := (S.feasible_iff p y t).mp ht
  intro i
  have := hp.lower d t hb hc hz i
  dsimp [d] at this
  omega

/-- The compressed objective on the original variables has zero cost on
private coordinates. -/
def pad (r : ℕ) (w : Fin n → ℤ) : Fin (n+r) → ℤ :=
  Fin.append w (fun _ ↦ 0)

theorem pad_dot (w y : Fin n → ℤ) (t : Fin r → ℤ) :
    pad r w ⬝ᵥ Fin.append y t = w ⬝ᵥ y := by
  unfold pad dotProduct
  rw [Fin.sum_univ_add]
  simp

def restrict (z : Fin (n+r) → ℤ) : Fin n → ℤ := fun i ↦ z (Fin.castAdd r i)

theorem unpair (z : Fin (n+r) → ℤ) :
    Fin.append (restrict z) (fun j : Fin r ↦ z (Fin.natAdd n j)) = z := by
  ext j
  induction j using Fin.addCases <;> simp [restrict]

def Optimum (w : Fin n → ℤ) : Option (Fin n → ℤ) → Prop
  | none => ∀ y, ¬ S.Allows y
  | some z => S.Allows z ∧ ∀ y, S.Allows y → w ⬝ᵥ y ≤ w ⬝ᵥ z

theorem optimum_of_box (hp : Private p S.k) {w : Fin n → ℤ} {o}
    (ho : (S.box p).Optimum (pad r w) o) : S.Optimum w (o.map restrict) := by
  cases o with
  | none =>
    intro y hy
    obtain ⟨t,ht⟩ := (S.realize p hp).mp hy
    exact ho _ ht
  | some z =>
    let t := fun j : Fin r ↦ z (Fin.natAdd n j)
    have he : Fin.append (restrict z) t = z := unpair z
    change S.Allows (restrict z) ∧ _
    refine ⟨(S.realize p hp).mpr ⟨t,by rw [he]; exact ho.1⟩,fun y hy ↦ ?_⟩
    obtain ⟨s,hs⟩ := (S.realize p hp).mp hy
    have hb := ho.2 _ hs
    rw [pad_dot,← he,pad_dot] at hb
    exact hb

end Strip

end GroupOptimization.TrimodularIP.Short
