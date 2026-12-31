import GeneralDeltaIP.Port.Transport

/-! # Equality of the third marker with the sum of the first two

No distinctness or rank assumption is needed on the comparison markers.
One width-three equation enforces the required relation.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {ι κ μ : Type} {P : Submodule (ZMod 2) (ι → ZMod 2)}
variable {V R : Submodule (ZMod 2) (κ → ZMod 2)}

theorem mem_matching_elim {a : μ → ι} {b : μ → κ} {x : ι → ZMod 2} {y : κ → ZMod 2} :
    Sum.elim x y ∈ matching P V a b ↔ x ∈ P ∧ y ∈ V ∧ ∀ j, x (a j) = y (b j) := by
  rw [mem_matching,mem_directSum,and_assoc]
  rfl

def triangleForm (b : Fin 3 → κ) : (κ → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  let p : κ → ((κ → ZMod 2) →ₗ[ZMod 2] ZMod 2) := LinearMap.proj
  p (b 2) - (p (b 0) + p (b 1))

theorem mem_ker_triangleForm {b : Fin 3 → κ} {y : κ → ZMod 2} :
    y ∈ LinearMap.ker (triangleForm b) ↔ y (b 2) = y (b 0) + y (b 1) := by
  rw [LinearMap.mem_ker,triangleForm,LinearMap.sub_apply,sub_eq_zero]
  rfl

theorem sparse_triangleForm (b : Fin 3 → κ) : SparseEquation 3 (triangleForm b) := by
  classical
  refine ⟨Finset.univ.image b,Finset.card_image_le.trans (by simp),fun y hy ↦ ?_⟩
  have hz (j) : y (b j) = 0 := hy _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  apply LinearMap.mem_ker.mp
  rw [mem_ker_triangleForm,hz,hz,hz,add_zero]

theorem Covers.triangle (hcov : Covers 3 V R) {b : Fin 3 → κ}
    (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    ∀ y ∈ R, y (b 2) = y (b 0) + y (b 1) := by
  have hV : V ≤ LinearMap.ker (triangleForm b) :=
    fun y hy ↦ mem_ker_triangleForm.mpr (hb y hy)
  exact fun _ hy ↦ mem_ker_triangleForm.mp (hcov _ (sparse_triangleForm b) hV hy)

end GroupOptimization.GeneralDeltaIP.Binary
