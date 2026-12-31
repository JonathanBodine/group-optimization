import GeneralDeltaIP.PieceBound.Blocks
import GeneralDeltaIP.PieceBound.Scalar

/-! # Cancelling a set of coordinates

A block has a fixed charge from its pieces and a variable cost from
its remaining absolute entries. Merging blocks with opposite signs
saves at least two units on one coordinate. Thus a minimum partition
has no nonzero entries on the tracked coordinates. A fully balanced
block may use a larger budget, needed for the last cancellation.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.PieceBound

open Finset

variable {I V : Type} [DecidableEq I] [DecidableEq V]

private theorem saving (R : Finset V) (x y : V → ℤ) {v : V} (hv : v ∈ R)
    (pos : 0 < x v) (neg : y v < 0) :
    (∑ u ∈ R, |(x+y) u|) + 2 ≤ (∑ u ∈ R, |x u|) + ∑ u ∈ R, |y u| := by
  have rest : (∑ u ∈ R.erase v, |(x+y) u|) ≤
      (∑ u ∈ R.erase v, |x u|) + ∑ u ∈ R.erase v, |y u| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun u _ ↦ abs_add_le _ _
  rw [← add_sum_erase _ (fun u ↦ |(x+y) u|) hv, ← add_sum_erase _ (fun u ↦ |x u|) hv,
    ← add_sum_erase _ (fun u ↦ |y u|) hv, Pi.add_apply, abs_eq_max_neg, abs_of_pos pos,
    abs_of_neg neg]
  omega

variable (w : I → V → ℤ) (τ : I → ℤ) (R : Finset V) (K : ℤ)

def Allowed (X : Finset I) : Prop :=
  ((∑ i ∈ X, τ i) + (∑ v ∈ R, |(∑ i ∈ X, w i) v|) ≤ 2) ∨
  ((∑ i ∈ X, τ i) ≤ K ∧ (∑ i ∈ X, w i) = 0)

omit [DecidableEq I] [DecidableEq V] in
theorem tight {X : Finset I} (ok : Allowed w τ R K X) (nz : (∑ i ∈ X, w i) ≠ 0) :
    (∑ i ∈ X, τ i) + (∑ v ∈ R, |(∑ i ∈ X, w i) v|) ≤ 2 :=
  ok.resolve_right fun h ↦ nz h.2

private theorem merge {X Y : Finset I} {v : V} (hv : v ∈ R)
    (hx : Allowed w τ R K X) (hy : Allowed w τ R K Y) (disj : Disjoint X Y)
    (pos : 0 < (∑ i ∈ X, w i) v) (neg : (∑ i ∈ Y, w i) v < 0) :
    Allowed w τ R K (X ∪ Y) := by
  have bx := tight w τ R K hx (fun e ↦ pos.ne' (congrFun e v))
  have by' := tight w τ R K hy (fun e ↦ neg.ne (congrFun e v))
  have save := saving R _ _ hv pos neg
  left
  rw [sum_union disj, sum_union disj]
  omega

variable [Fintype I]

theorem condense (small : ∀ i, τ i + (∑ v ∈ R, |w i v|) ≤ 2) (zero : ∑ i, w i = 0) :
    ∃ A : Finset (Finset I), Blocks A ∧ (∀ X ∈ A, Allowed w τ R K X) ∧
      (∀ G ⊆ A, Allowed w τ R K (G.biUnion id) → G.card ≤ 1) ∧
      ∀ X ∈ A, ∀ v ∈ R, (∑ i ∈ X, w i) v = 0 := by
  obtain ⟨A, h, ok, few⟩ := minimal (Allowed w τ R K)
    (fun i ↦ Or.inl (by simpa using small i))
  refine ⟨A, h, ok, few, ?_⟩
  intro X hx v hv
  by_contra nz
  have sum : (∑ Y ∈ A, (∑ i ∈ Y, w i) v) = 0 := by
    rw [← Finset.sum_apply, h.total, zero, Pi.zero_apply]
  obtain ⟨⟨Y, hy, pos⟩, ⟨Z, hz, neg⟩⟩ := opposite sum ⟨X, hx, nz⟩
  have ne : Y ≠ Z := by rintro rfl; omega
  have bound := merge w τ R K hv (ok Y hy) (ok Z hz) (h.disjoint hy hz ne) pos neg
  have le := few {Y,Z} (by simp [insert_subset_iff, hy, hz]) (by simpa using bound)
  simp [ne] at le

end GroupOptimization.GeneralDeltaIP.Flow.PieceBound
