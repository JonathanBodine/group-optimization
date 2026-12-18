module

public import GroupOptimization.Minimization.Shorten
import GroupOptimization.IP.ShortSum

/-!
# A product of m−1 copies suffices

Padding a short certificate with empty layers preserves the label and the
sum of layer costs. The product is used only by the algorithm. Existence of
a padding of the levels of an arbitrary competitor is a mathematical fact,
and no unbounded height is ever passed to the algorithm.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Height

open Finset

variable {V G : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
variable {A : List (V × V)} {o : V} {f : Finset V → ℚ} {z : V → ℤ}
variable {g : V → G} {r : G} {k : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem padded_sum {ι : Type} {s : Finset ι} (e : ↥s ↪ Fin k) (x : ι → Finset V)
    {D : Type*} [AddCommMonoid D] (p : Finset V → D) (hp : p ∅ = 0) :
    (∑ i, p (Function.extend e (fun j ↦ x j.val) (fun _ ↦ ∅) i)) = ∑ j ∈ s, p (x j) := by
  rw [← sum_subset (subset_univ (univ.image e)), sum_image e.injective.injOn]
  · simp only [e.injective.extend_apply]
    exact (sum_subtype s (fun _ ↦ Iff.rfl) (fun j ↦ p (x j))).symm
  · intro i _ hi
    rw [Function.extend_apply' _ _ _ (fun h ↦ hi (by simpa using h))]
    exact hp

/-- Shorten a walk with the specified gain and pad it with empty layers. -/
theorem padWalk {N : ℕ} (steps : Fin N → Finset V)
    (hm : ∀ i, steps i ∈ (domain A).family)
    (hr : ∑ i, total g (layer o (steps i)) = r) (h0 : f ∅ = 0) :
    ∃ xs : Fin (Fintype.card G - 1) → Finset V, (∀ i, xs i ∈ (domain A).family) ∧
      total g (realize o univ xs) = r ∧
      (Nonnegative A o f → ∑ i, charge o f (xs i) ≤ ∑ i, charge o f (steps i)) := by
  classical
  obtain ⟨s, hs, he, hc⟩ := GroupOptimization.IP.short_subsum
    (fun i ↦ total g (layer o (steps i))) univ
  let e := (Fintype.equivFin ↥s).toEmbedding.trans (Fin.castLEEmb
    (show Fintype.card ↥s ≤ Fintype.card G - 1 by rw [Fintype.card_coe]; omega))
  let xs := Function.extend e (fun j ↦ steps j.val) (fun _ ↦ ∅)
  refine ⟨xs, fun i ↦ ?_, ?_, fun hn ↦ ?_⟩
  · unfold xs
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact hm _
    rw [Function.extend_apply' _ _ _ h]
    exact empty_mem _
  · have h : layer o (∅ : Finset V) = 0 := by ext; simp [layer, ind]
    unfold realize xs
    rw [padded_sum e steps (layer o) h,map_sum]
    exact he.trans hr
  unfold xs
  rw [padded_sum e steps (charge o f) (charge_empty o h0)]
  exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ hn _ (hm i))

end GroupOptimization.GroupSFM.Height
