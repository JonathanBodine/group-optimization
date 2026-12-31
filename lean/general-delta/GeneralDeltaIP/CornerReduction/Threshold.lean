import GeneralDeltaChallenges.CornerPacking

/-! # Selecting a threshold of nonzero value

Three integral potentials with tiny cyclic differences lie in two
consecutive levels. The upper cut at their maximum preserves all
three differences and every other cut has zero trace. Grouping tags
by this maximum gives a cut of nonzero total value.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.CornerReduction

open Finset Corner

variable {V I G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype I]

private theorem spread {x : Fin 3 → ℤ} (small : Tiny (delta x)) (i j : Fin 3) :
    x i - x j ≤ 1 := by
  have cycle : ∀ s t : Fin 3, s = t ∨ s = t - 1 ∨ t = s - 1 := by decide
  rcases cycle i j with eq | eq | eq
  · simp [eq]
  · rw [eq]
    exact (abs_le.mp (small j)).2
  rw [eq]
  have h : -1 ≤ x (i - 1) - x i := (abs_le.mp (small i)).1
  omega

private theorem level (p : V → ℤ) (c : Fin 3 → V) (small : Tiny (delta (p ∘ c))) :
    ∃ t : ℤ, ∀ u : ℤ, trace c (univ.filter (fun x ↦ u ≤ p x)) =
      if t = u then delta (p ∘ c) else 0 := by
  obtain ⟨j, _, top⟩ := univ.exists_max_image (p ∘ c) ⟨0, mem_univ _⟩
  refine ⟨p (c j), fun u ↦ ?_⟩
  funext l
  have lo (k) : p (c j) - p (c k) ≤ 1 := spread small j k
  have hi (k) : p (c k) ≤ p (c j) := top k (mem_univ _)
  have := lo l
  have := lo (l - 1)
  have := hi l
  have := hi (l - 1)
  simp only [trace, delta, bits, mem_filter, mem_univ, true_and, Function.comp_apply,
    ite_apply, Pi.zero_apply]
  split_ifs <;> omega

theorem threshold (T : I → TransferTable G) (c : I → Fin 3 → V) (p : V → ℤ) (a : I → Tag G)
    (ok : ∀ i, (T i).allow (delta (p ∘ c i)) (a i)) (nz : ∑ i, (a i).2 ≠ 0) :
    ∃ (S : Finset V) (b : I → Tag G), (∀ i, (T i).allow (trace (c i) S) (b i)) ∧
      (∑ i, (b i).2) ≠ 0 ∧ ∀ i, delta (p ∘ c i) ∈ (T i).high → trace (c i) S ∈ (T i).high := by
  choose t ht using fun i ↦ level p (c i) ((T i).small _ _ (ok i))
  have mem : ∀ i ∈ univ, t i ∈ univ.image t := fun i hi ↦ mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to mem] at nz
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero nz
  refine ⟨univ.filter (fun x ↦ u ≤ p x), fun i ↦ if t i = u then a i else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [ht]
    split
    · exact ok i
    exact (T i).zero
  · simpa [sum_filter, apply_ite Prod.snd] using hu
  intro i hi
  rw [ht]
  split
  · exact hi
  exact (T i).high.zero_mem

end GroupOptimization.GeneralDeltaIP.Packing.CornerReduction
