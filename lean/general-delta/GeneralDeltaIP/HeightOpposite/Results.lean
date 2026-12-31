import GeneralDeltaChallenges.HeightAnchor
import GeneralDeltaIP.HeightIntervals.Interpolate

/-! # A short path to the reversed literal

Take the odd part of the capped distance to the reversed literal.
Each test permits the entire interval between plus and minus its live
length. The distance inequalities place our comparisons in those
intervals, so the height bound applies to the odd part.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Gain
open scoped Classical

variable {n : ℕ} (D : Atlas n) (F : Finset (Fin n))

private theorem distances (target : D.V) (cap : ℕ) :
    ∃ d : D.V → ℕ, d target = 0 ∧ (∀ v, d v = cap ∨ D.Path F (d v) v target) ∧
      ∀ (j : D.J) a b, D.Step j a b → (d a : ℝ) ≤ (D.live F j).card + (d b : ℝ) := by
  have ex (v : D.V) : ∃ k, k = cap ∨ D.Path F k v target := ⟨cap,.inl rfl⟩
  let d := fun v ↦ Nat.find (ex v)
  have spec (v) : d v = cap ∨ D.Path F (d v) v target := Nat.find_spec (ex v)
  refine ⟨d,Nat.eq_zero_of_le_zero (Nat.find_min' (ex target) (.inr (.here _))),spec,?_⟩
  intro j a b step
  suffices d a ≤ (D.live F j).card + d b by exact_mod_cast this
  rcases spec b with eq | path
  · rw [eq]
    exact (Nat.find_min' (ex a) (.inl rfl)).trans (Nat.le_add_left _ _)
  exact Nat.find_min' (ex a) (.inr (.cons step path))

private def radius (i : Fin n) : ℝ := if i ∈ F then 1 else 0

private theorem passesBox (ok : D.Local) {p : D.V → ℝ}
    (diff : ∀ j, |D.value j p| ≤ (D.live F j).card) :
    D.Passes (-(radius F)) (radius F) p := by
  intro j
  let x := fun i ↦ if i ∈ F then realGain (D.z j) i else 0
  have box (i) : |x i| ≤ radius F i := by
    by_cases hi : i ∈ F
    · simp only [x,radius,hi,ite_true,realGain]
      exact_mod_cast ok.unit j i
    simp [x,radius,hi]
  have top : realGain (D.z j) ⬝ᵥ x = ((D.live F j).card : ℝ) := by
    have same : realGain (D.z j) ⬝ᵥ x = ∑ i ∈ D.live F j, (1 : ℝ) := by
      rw [dotProduct,Atlas.live,sum_filter]
      refine Eq.trans (sum_subset (subset_univ F) ?_).symm ?_
      · intro i _ hi
        simp [x,hi]
      exact sum_congr rfl fun i hi ↦ by
        have small := ok.unit j i
        have ternary : D.z j i = 0 ∨ D.z j i = 1 ∨ D.z j i = -1 := by
          have := abs_le.mp small
          omega
        rcases ternary with h | h | h <;> simp [x,hi,realGain,h]
    simpa using same
  have bot : realGain (D.z j) ⬝ᵥ (-x) = -((D.live F j).card : ℝ) := by
    rw [dotProduct_neg,top]
  exact interpolate _ _ _ _ _ _ ⟨-x,fun i ↦ abs_le.mp (by rw [Pi.neg_apply,abs_neg]; exact box i),bot⟩
    ⟨x,fun i ↦ abs_le.mp (box i),top⟩ (abs_le.mp (diff j)).1 (abs_le.mp (diff j)).2

private theorem oddBound {H : ℕ} (ok : D.Valid) (bound : D.Bounded F H)
    {p : D.V → ℝ} (odd : D.Odd p) (diff : ∀ j, |D.value j p| ≤ (D.live F j).card) :
    ∀ v, |p v| ≤ H := by
  have rad (i) : 0 ≤ radius F i ∧ radius F i ≤ 1 := by
    unfold radius
    split <;> simp
  obtain ⟨x,box,real⟩ := ok.lift _ _ p (fun i ↦ neg_le_self (rad i).1) odd
    (passesBox D F ok.toLocal diff)
  have size (i) : |x i| ≤ radius F i := abs_le.mpr (box i)
  refine bound x p ?_ (fun i ↦ (size i).trans (rad i).2) real
  intro i hi
  exact abs_nonpos_iff.mp (by simpa [radius,hi] using size i)

theorem opposite : Opposite := by
  intro n H D F ok bound v
  obtain ⟨d,zero,spec,step⟩ := distances D F (D.G.rev v) (2*H+1)
  let p := fun w ↦ ((d w : ℝ) - d (D.G.rev w))/2
  have odd : D.Odd p := by
    intro w
    unfold p
    rw [D.G.inv,← neg_div,neg_sub]
  have diff (j) : |D.value j p| ≤ (D.live F j).card := by
    have ab := step j _ _ (.inl ⟨rfl,rfl⟩)
    have ba := step j _ _ (.inr (.inl ⟨rfl,rfl⟩))
    have revab := step j _ _ (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    have revba := step j _ _ (.inr (.inr (.inr ⟨rfl,rfl⟩)))
    unfold Atlas.value p
    rw [abs_le]
    constructor <;> linarith
  have le := (le_abs_self _).trans (oddBound D F ok bound odd diff v)
  unfold p at le
  rw [zero,Nat.cast_zero,sub_zero] at le
  have size : d v ≤ 2*H := by exact_mod_cast (show (d v : ℝ) ≤ 2*H by linarith)
  rcases spec v with eq | path
  · omega
  exact ⟨d v,size,path⟩

end GroupOptimization.GeneralDeltaIP.Terrain
