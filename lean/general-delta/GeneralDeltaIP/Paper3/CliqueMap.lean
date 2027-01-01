import GeneralDeltaIP.Paper3.CliqueCenter

/-!
# Column operations on a spanning clique
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

namespace Kp

variable {E M N : Type}

abbrev Mat (M E : Type) := Matrix M E (ZMod 2)

def colMap (p : Bits M →ₗ[ZMod 2] Bits N) (A : Mat M E) : Mat N E :=
  Matrix.of fun i e ↦ p (A.col e) i

@[simp] theorem colMap_col (p : Bits M →ₗ[ZMod 2] Bits N) (A : Mat M E) (e : E) :
    (colMap p A).col e = p (A.col e) := rfl

variable [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]

omit [Fintype M] [Fintype N] in
theorem complete_map {A : Mat M E} (full : Complete A)
    (p : Bits M →ₗ[ZMod 2] Bits N) (f : N → M)
    (hf : ∀ j, p (Pi.single (f j) 1) = Pi.single j 1) :
    Complete (colMap p A) := by
  constructor
  · intro i
    obtain ⟨e,he⟩ := full.units (f i)
    exact ⟨e,by rw [colMap_col,he,hf]⟩
  intro i j h
  have ne : f i ≠ f j := by
    intro eq
    have same := congrFun ((hf i).symm.trans ((congrArg (fun a ↦
      p (Pi.single a 1)) eq).trans (hf j))) i
    simp [h] at same
  obtain ⟨e,he⟩ := full.pairs _ _ ne
  exact ⟨e,by rw [colMap_col,he,map_add,hf,hf]⟩

theorem basis_sum (x : Bits M) : ∑ i, x i • Pi.single i (1 : ZMod 2) = x := by
  simpa using (Pi.basisFun (ZMod 2) M).sum_repr x

omit [DecidableEq N] in
theorem pull (p : Bits M →ₗ[ZMod 2] Bits N) (u : Bits N) (x : Bits M) :
    (fun i ↦ u ⬝ᵥ p (Pi.single i 1)) ⬝ᵥ x = u ⬝ᵥ p x := by
  nth_rw 2 [← basis_sum x]
  rw [map_sum,dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,dotProduct_smul,smul_eq_mul,mul_comm]

omit [DecidableEq N] in
theorem shows_center {U : Space E} {A : Mat M E} (showing : Shows U A)
    (p : Bits M →ₗ[ZMod 2] Bits N) (f : N → M)
    (S : Set E) (vanish : ∀ e ∈ S, p (A.col e) = 0)
    (detect : ∀ v : Bits M, (∀ e ∈ S, v ⬝ᵥ A.col e = 0) →
      ∀ i, v i = (v ∘ f) ⬝ᵥ p (Pi.single i 1)) :
    Shows (center U S) (colMap p A) := by
  intro z
  rw [mem_center_iff,showing]
  constructor
  · rintro ⟨⟨v,hv⟩,hz⟩
    have eq : v = fun i ↦ (v ∘ f) ⬝ᵥ p (Pi.single i 1) :=
      funext (detect v fun e he ↦ (hv e).symm.trans (hz e he))
    exact ⟨v ∘ f,fun e ↦ (hv e).trans (by nth_rw 1 [eq]; exact pull p _ _)⟩
  rintro ⟨u,hu⟩
  refine ⟨⟨_,fun e ↦ (hu e).trans (pull p u _).symm⟩,?_⟩
  intro e he
  rw [hu,colMap_col,vanish e he,dotProduct_zero]

variable [Fintype E]

theorem step {U : Space E} {A : Mat M E} (shows : Shows U A)
    (full : Complete A) (e : E) (big : 3 ≤ wt (A.col e)) :
    nonregularity (center U (labelsOn A (support (A.col e)))) + 1 ≤ nonregularity U := by
  let S := labelsOn A (support (A.col e))
  have ne : nonregularity (project U S) ≠ 0 := by
    intro hz
    have h := fanoGrade U A shows full ∅ e (by simpa [wt] using big)
    rw [Set.empty_union] at h
    exact h (regular_grade_of_regular_project U
      (fun _ he ↦ Set.Subset.trans he (Set.empty_subset _)) ((vanishing _).mp hz))
  exact (Nat.add_comm _ _).le.trans
    ((Nat.add_le_add_right (Nat.one_le_iff_ne_zero.mpr ne) _).trans (center_flag_add U S))

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
