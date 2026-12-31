import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.Binary.Projection

/-!
# Ordered lists respecting a cut

The first group of positions reads the projected coordinates, and the second
reads the complementary section. A common bijection specifies the row and
column order for the block determinant.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Cap

open Matrix Binary

variable {ι : Type} {r p q : ℕ} {S : Set ι}

def cutList (e : (Fin p ⊕ Fin q) ≃ Fin r) (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S) :
    Fin r → ι := Sum.elim (fun i ↦ (I i).val) (fun j ↦ (J j).val) ∘ e.symm

@[simp] theorem cutList_inl (e : (Fin p ⊕ Fin q) ≃ Fin r)
    (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S) (i : Fin p) :
    cutList e I J (e (.inl i)) = (I i).val := by simp [cutList]

@[simp] theorem cutList_inr (e : (Fin p ⊕ Fin q) ≃ Fin r)
    (I : Fin p → ↥(Sᶜ : Set ι)) (J : Fin q → S) (j : Fin q) :
    cutList e I J (e (.inr j)) = (J j).val := by simp [cutList]

variable [Fintype ι] {L : Submodule ℚ (ι → ℚ)}
variable {A : Matrix (Fin r) ι ℤ} {B : Matrix (Fin p) ↥(Sᶜ : Set ι) ℤ}
variable {C : Matrix (Fin q) S ℤ}

theorem Presents.cut_ranks (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) : p + q = r := by
  rw [← hA.dim, ← hB.dim, ← hC.dim, add_comm, finrank_sectionSpace_add_finrank_project]

noncomputable def Presents.cutEquiv (hA : Presents A L) (hB : Presents B (project L Sᶜ))
    (hC : Presents C (sectionSpace L S)) : (Fin p ⊕ Fin q) ≃ Fin r :=
  Fintype.equivOfCardEq (by simp [hA.cut_ranks hB hC])

end GroupOptimization.GeneralDeltaIP.Cap
