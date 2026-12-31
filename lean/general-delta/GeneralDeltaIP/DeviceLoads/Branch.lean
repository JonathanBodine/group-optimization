import GeneralDeltaIP.DeviceLoads.Round
import GeneralDeltaIP.OppositeSupply.Results

/-!
# Excessive mass on an incident side forces a high direction

The weighted family provides the positive multiple. The opposite supply
bound leaves more than `m` atoms in the other direction, so applying
the same rounding lemma with unit weights gives the negative multiple.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Node

open Finset Matrix Gain
open scoped Classical

variable {N n e b l : ℕ} {G : Type} [AddCommGroup G] {D : Arena N n e}
  (P : Node G D b l) {d C k s m : ℕ} {B : Finset (Fin n)}

theorem common_trace_load (hd : 0 < d) (center : D.Center d C) (sealed : D.Seal P.R B)
    (bound : B.card ≤ s) (cap : D.Cap P.R k) {j : Fin l} (hj : P.L.S.incident P.u j)
    (A : Arm G) (spec : ∀ t a v, A.Attains t a v ↔ P.realize (.inr j) t a v)
    (t : Transfer) (root : Root t) (low : ¬ A.High m t)
    {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (trace : ∀ h, f h ∘ P.L.trace j = t)
    (nn : ∀ h, 0 ≤ w h) (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1) :
    (∑ h, w h) ≤ ((d * ((s + 2) * (C + 1) + k + m) : ℕ) : ℝ) := by
  by_contra! large
  apply low
  constructor
  · apply P.weighted_trace hj A spec t f w work trace nn load
    refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) large
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hd)
  · obtain ⟨q, g, good, unit, mass⟩ := oppositeSupply D P.R B hd center sealed cap
      (P.L.trace j) t (P.L.balanced j) root f w work trace nn load
    have many : m < q := by
      by_contra! small
      apply large.not_ge
      refine mass.trans ?_
      push_cast
      gcongr
    rw [neg_smul, ← smul_neg]
    apply P.weighted_trace hj A spec (-t) g (fun _ ↦ 1)
      (fun i ↦ (good i).1) (fun i ↦ (good i).2.2.1) (fun _ ↦ zero_le_one)
    · intro a
      simp only [one_mul]
      exact_mod_cast unit a
    · simpa using (Nat.cast_lt (α := ℝ)).mpr many

theorem branch_load (hd : 0 < d) (center : D.Center d C) (sealed : D.Seal P.R B)
    (bound : B.card ≤ s) (cap : D.Cap P.R k) (j : Fin l)
    (A : Arm G) (spec : ∀ t a v, A.Attains t a v ↔ P.realize (.inr j) t a v)
    (t : Transfer) (root : Root t) (low : ¬ A.High m t)
    {H : Type} [Fintype H] (f : H → Fin n → ℤ) (w : H → ℝ)
    (work : ∀ h, D.Work P.R (f h)) (nn : ∀ h, 0 ≤ w h)
    (load : ∀ i, ∑ h, w h * (f h (D.π i) : ℝ) ≤ 1) :
    (∑ h, if P.signal (.inr j) (f h) = t then w h else 0) ≤
      ((d * ((s + 2) * (C + 1) + k + m) : ℕ) : ℝ) := by
  by_cases hj : P.L.S.incident P.u j
  case neg =>
    simp only [signal, ite_eq_right hj, ite_eq_right root.2.2.symm, sum_const_zero]
    positivity
  let S := univ.filter fun h ↦ P.signal (.inr j) (f h) = t
  rw [← sum_filter]
  change ∑ h ∈ S, w h ≤ _
  rw [← sum_attach S w]
  apply P.common_trace_load hd center sealed bound cap hj A spec t root low
    (fun h : S ↦ f h) (fun h ↦ w h) (fun h ↦ work h) _ (fun h ↦ nn h)
  · intro a
    let cost (h : H) := w h * (f h (D.π a) : ℝ)
    change (∑ h ∈ S.attach, cost h.val) ≤ 1
    rw [sum_attach]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_).trans (load a)
    exact fun h _ _ ↦ mul_nonneg (nn h) (by exact_mod_cast (work h).pos a)
  · intro h
    simpa only [signal, ite_eq_left hj] using (mem_filter.mp h.property).2

end GroupOptimization.GeneralDeltaIP.Packing.Node
