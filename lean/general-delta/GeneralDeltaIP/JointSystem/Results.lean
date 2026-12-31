import GeneralDeltaChallenges.SignedExtension
import GroupOptimization.GroupConstrainedIP.Lemmas.TUAlgorithm

/-!
# Joint equations on all signed-tree coordinates

Apply Paper II, Lemma 5.3, with the full subtree and the identity
projection. Reindex the two column blocks by the prescribed numbering.
The same block equation describes both the integer and real kernels.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {N b k n s : ℕ}

private theorem block_kernel {ι κ R : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] (P : Matrix κ ι R) (g : κ ≃ Fin s) (e : ι ⊕ κ ≃ Fin n) (x : Fin n → R) :
    ((-P).fromCols (1 : Matrix κ κ R)).submatrix g.symm e.symm *ᵥ x = 0 ↔
      (fun i ↦ x (e (.inr i))) = P *ᵥ (fun i ↦ x (e (.inl i))) := by
  have reindex (z : κ → R) : z ∘ g.symm = 0 ↔ z = 0 := by
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]; rfl⟩
    simpa using congrFun h (g i)
  rw [submatrix_mulVec_equiv, reindex, fromCols_mulVec, one_mulVec, neg_mulVec,
    neg_add_eq_zero, eq_comm]
  rfl

private theorem full_image {R : Type} [CommRing R] (S : SignedTree N b k)
    (x : Coordinates N k → R) :
    jointImage S univ Set.univ (fun i ↦ x i.val) ↔ Joint S univ x := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, fun _ ↦ rfl⟩⟩
  rintro ⟨y, hy, he⟩
  have eq : y = x := funext fun i ↦ he ⟨i, Set.mem_univ i⟩
  rwa [← eq]

private theorem projection_system (S : SignedTree N b k) (I : Set (Coordinates N k))
    (ρ : I ≃ Fin n) (J : Finset I) (P : Matrix ↥(Jᶜ) J ℤ)
    (hp : JointProjection S univ I J P) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin n) ℤ), A.IsTotallyUnimodular ∧
      (∀ x : Fin n → ℤ, A *ᵥ x = 0 ↔ jointImage S univ I (x ∘ ρ)) ∧
      (∀ x : Fin n → ℝ, realMatrix A *ᵥ x = 0 ↔ jointImage S univ I (x ∘ ρ)) := by
  let split : J ⊕ ↥(Jᶜ) ≃ I :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl))).trans
      (Equiv.sumCompl (fun i : I ↦ i ∈ J))
  let e := split.trans ρ
  let g := Fintype.equivFin ↥(Jᶜ)
  let B := (-P).fromCols (1 : Matrix ↥(Jᶜ) ↥(Jᶜ) ℤ)
  refine ⟨_, B.submatrix g.symm e.symm, hp.1.submatrix _ _, ?_, ?_⟩
  · intro x
    unfold B
    rw [block_kernel, hp.2.1]
    rfl
  · intro x
    unfold realMatrix B
    rw [← submatrix_map, fromCols_map, Matrix.map_neg _ (map_neg _),
      Matrix.map_one _ (map_zero _) (map_one _), block_kernel, hp.2.2]
    rfl

theorem jointSystem : JointSystem := by
  intro N b k n S valid ρ
  obtain ⟨_, _, _, _, alg⟩ := jointTUSystem
  obtain ⟨_, _, _, _, _, _, J, P, _, hp, _⟩ :=
    (alg S valid univ (Traces.fullSubtree S) Set.univ (fun i _ ↦ Traces.whole valid i)).1
  obtain ⟨s, A, tu, int, real⟩ :=
    projection_system S Set.univ ((Equiv.Set.univ _).trans ρ) J P hp
  exact ⟨s, A, tu, fun x ↦ (int x).trans (full_image S (x ∘ ρ)),
    fun x ↦ (real x).trans (full_image S (x ∘ ρ))⟩

end GroupOptimization.GeneralDeltaIP.Packing
