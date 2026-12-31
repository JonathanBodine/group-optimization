import GeneralDeltaChallenges.Glue
import GeneralDeltaIP.Glue.Signing

/-! # Compatible signs at an edge and at a triangle

A triangle yields an all-ones binary kernel vector on its three columns.
Paper II lifts this vector to a signed dependence. Consequently the sum of
the first two signed activities is, up to sign, the third activity.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Matrix Polyhedra Verifier

variable {ι : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}

theorem Triangle.relation {U : Submodule (ZMod 2) (ι → ZMod 2)} {a : Fin 3 → ι}
    (h : Triangle U a) {x} (hx : x ∈ U) : x (a 2) = x (a 0) + x (a 1) :=
  (h.2 _ _ _).mp ⟨x,hx,rfl,rfl,rfl⟩

namespace Glue

/-- Repeating the same marker with opposite signs encodes a single check. -/
theorem edge_compatible (A : Matrix (Fin r) ι ℤ) (i : ι) :
    Compatible A (fun _ ↦ i) ![1,-1] := by
  constructor
  · intro k
    fin_cases k <;> decide
  · intro u _
    simp [Ternary]

private theorem signed_dependence (hA : A.IsTotallyUnimodular) {a : Fin 3 → ι}
    (ha : ∀ x ∈ rowSpace A, x (a 2) = x (a 0) + x (a 1)) :
    ∃ t : Fin 3 → ℤ, (∀ k, t k = 1 ∨ t k = -1) ∧
      ∀ i, A i (a 0) * t 0 + A i (a 1) * t 1 + A i (a 2) * t 2 = 0 := by
  have hz : ((A.submatrix id a).map (Int.castRingHom (ZMod 2))) *ᵥ
      (fun _ ↦ ((1 : ℤ) : ZMod 2)) = 0 := by
    funext i
    have hi := ha ((A.map (Int.castRingHom (ZMod 2))).row i) (Submodule.subset_span ⟨i,rfl⟩)
    change (A i (a 2) : ZMod 2) = A i (a 0) + (A i (a 1) : ZMod 2) at hi
    simp only [mulVec,dotProduct,Fin.sum_univ_three,Matrix.map_apply,submatrix_apply,
      id_eq,Int.coe_castRingHom,Int.cast_one,mul_one,Pi.zero_apply]
    rw [← hi]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨t,ht,he⟩ := binary_signing (hA.submatrix id a) (fun _ ↦ 1) hz
  refine ⟨t,fun k ↦ ?_,fun i ↦ ?_⟩
  · have h := ht k
    unfold Matches Ternary at h
    omega
  · simpa [mulVec,dotProduct,Fin.sum_univ_three] using congrFun he i

/-- The dependence suffices even if the projection has lost rank. -/
theorem compatible_of_relation (hA : A.IsTotallyUnimodular) {a : Fin 3 → ι}
    (ha : ∀ x ∈ rowSpace A, x (a 2) = x (a 0) + x (a 1)) :
    ∃ e, Compatible A (a ∘ Fin.castSucc) e := by
  obtain ⟨t,ht,he⟩ := signed_dependence hA ha
  refine ⟨t ∘ Fin.castSucc,fun k ↦ ht _,fun u hu ↦ ?_⟩
  change Ternary (activity A u (a 0) * t 0 + activity A u (a 1) * t 1)
  have hsum : activity A u (a 0) * t 0 + activity A u (a 1) * t 1 +
      activity A u (a 2) * t 2 = 0 := by
    simp only [activity,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    linear_combination u i * he i
  rw [eq_neg_of_add_eq_zero_left hsum,← mul_neg]
  exact ternary_scale (hu _) (by rcases ht 2 with h | h <;> simp [h])

theorem triangle_compatible (hA : A.IsTotallyUnimodular) {a : Fin 3 → ι}
    (ha : Triangle (rowSpace A) a) :
    ∃ e, Compatible A (a ∘ Fin.castSucc) e :=
  compatible_of_relation hA (fun _ hx ↦ ha.relation hx)

end Glue

end GroupOptimization.GeneralDeltaIP.Binary
