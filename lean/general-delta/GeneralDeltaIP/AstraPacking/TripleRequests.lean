import GeneralDeltaIP.AstraPacking.Corner

/-! # Theorem 17.3. Combining the requests on the three pairs at a private center -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word

open Packing Finset
open scoped Classical

variable {E : Type} [Fintype E]

namespace Triple

theorem mask [DecidableEq E] (t : E × Fin 3 → ℤ) (U : Finset (E × Fin 3)) :
    ∑ r ∈ U, t r • Corner.delta (Pi.single r.2 1) =
      Corner.delta (fun j ↦ ∑ i, if (i,j) ∈ U then t (i,j) else 0) := by
  have column (j : Fin 3) :
      ∑ r ∈ U, t r * (Pi.single r.2 1 : Fin 3 → ℤ) j =
        ∑ i, if (i,j) ∈ U then t (i,j) else 0 := by
    rw [← univ_inter U, ← sum_ite_mem, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_single j]
    · simp
    · intro k _ ne
      simp [ne.symm]
    · simp
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Corner.delta, mul_sub,
    sum_sub_distrib, column]

theorem tiny [DecidableEq E] (y : E → Fin 3 → ℤ) (c : E → ℤ)
    (bit : ∀ i j, y i j = 0 ∨ y i j = 1) (bit' : ∀ i, c i = 0 ∨ c i = 1)
    (U : Finset (E × Fin 3)) (one : ∀ r ∈ U, ∀ s ∈ U, r.1 = s.1) :
    Tiny (∑ r ∈ U, (y r.1 r.2 - c r.1) • Corner.delta (Pi.single r.2 1)) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨⟨i,j⟩,mem⟩
  · simp [Tiny]
  rw [mask (fun r ↦ y r.1 r.2 - c r.1)]
  have entry (k : Fin 3) :
      (∑ l, if (l,k) ∈ U then y l k - c l else 0) =
        if (i,k) ∈ U then y i k - c i else 0 := by
    rw [sum_eq_single i]
    · intro l _ ne
      exact ite_eq_right (fun h ↦ ne (one (l,k) h (i,j) mem))
    · simp
  intro k
  simp only [Corner.delta, entry]
  have := bit' i
  have h := bit i k
  have g := bit i (k-1)
  rw [abs_le]
  split_ifs <;> omega

end Triple

theorem tripleRequests {E G : Type} [Fintype E] [AddCommGroup G] {q : ℕ} (P : Page G)
    (card : Fintype.card E ≤ q) (y : E → Fin 3 → ℤ) (c : E → ℤ) (b : E → Fin 3 → G)
    (bit : ∀ i j, y i j = 0 ∨ y i j = 1) (bit' : ∀ i, c i = 0 ∨ c i = 1)
    (ok : ∀ i j, P.allow ((y i j - c i) • Corner.delta (Pi.single j 1)) (b i j))
    (apart : Pairwise (fun i k ↦ (∃ j, (y i j - c i) • Corner.delta (Pi.single j 1) ∉ P.high) →
      ∀ l, (y k l - c k) • Corner.delta (Pi.single l 1) ∈ P.high)) :
    P.Request (3*q) (Corner.delta (∑ i, y i)) (∑ i, ∑ j, b i j) := by
  let x := fun r : E × Fin 3 ↦ (y r.1 r.2 - c r.1) • Corner.delta (Pi.single r.2 1)
  let z := fun r : E × Fin 3 ↦ b r.1 r.2
  let low := univ.filter (fun r ↦ x r ∉ P.high)
  have unique (r) (hr : r ∈ low) (s) (hs : s ∈ low) : r.1 = s.1 := by
    by_contra ne
    exact (mem_filter.mp hs).2 (apart ne ⟨r.2,(mem_filter.mp hr).2⟩ s.2)
  have combine (U : Finset (E × Fin 3)) (sub : U ⊆ low) :
      P.allow (∑ r ∈ U, x r) (∑ r ∈ U, z r) := by
    induction U using Finset.induction_on with
    | empty => simpa using P.zero
    | @insert r U h ih =>
      have small : Tiny (∑ s ∈ insert r U, x s) :=
        Triple.tiny y c bit bit' _ (fun s hs t ht ↦ unique s (sub hs) t (sub ht))
      rw [sum_insert h] at small
      rw [sum_insert h, sum_insert h]
      exact P.add _ _ _ _ (ok r.1 r.2) (ih ((subset_insert _ _).trans sub)) small
  refine ⟨_,_,combine low Subset.rfl,E × Fin 3,inferInstance,lowᶜ,x,z,?_,
    fun r _ ↦ ok r.1 r.2,?_,?_,?_⟩
  · refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    omega
  · intro r hr
    simpa [low] using hr
  · rw [sum_add_sum_compl]
    unfold x
    rw [Triple.mask (fun r ↦ y r.1 r.2 - c r.1)]
    ext j
    simp only [Corner.delta, mem_univ, ite_true, sum_sub_distrib]
    rw [Finset.sum_apply, Finset.sum_apply]
    abel
  · rw [sum_add_sum_compl, Fintype.sum_prod_type]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
