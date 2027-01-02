import TrimodularIP.RepresentativeCode.Names
import TrimodularIP.Toolkit.Basis

/-! # Computing column descriptions over the reals using rational projections -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites

def extend (A : Mat ℚ m n) : Mat ℝ m n := A.map (Rat.castHom ℝ)

def image (A : Mat ℚ m n) := LinearMap.range (extend A).mulVecLin

def kernel (A : Mat ℚ m n) := LinearMap.ker (extend A).mulVecLin

theorem image_iff {A : Mat ℚ m n} {y} : y ∈ image A ↔ ∃ x, extend A *ᵥ x = y := Iff.rfl

theorem kernel_iff {A : Mat ℚ m n} {x} : x ∈ kernel A ↔ extend A *ᵥ x = 0 := Iff.rfl

theorem extend_mul {l : ℕ} (A : Mat ℚ m n) (B : Mat ℚ n l) :
    extend (A * B) = extend A * extend B := Matrix.map_mul

theorem zero_product (A : Mat ℚ m n) : A * Resign.project A = 0 := by
  ext i j
  exact congrFun (Resign.lands A j) i

theorem image_project (A : Mat ℚ m n) : image (Resign.project A) = kernel A := by
  ext x
  rw [image_iff,kernel_iff]
  constructor
  · rintro ⟨y,rfl⟩
    rw [mulVec_mulVec,← extend_mul,zero_product]
    simp [extend]
  intro h
  have hz : extend (Resign.reduced A) *ᵥ x = 0 :=
    funext fun i ↦ congrFun h (Greedy.order A ∅ rfl i)
  refine ⟨x,?_⟩
  have he : extend (Resign.project A) =
      1 - extend ((Resign.reduced A)ᵀ * (Resign.reduced A * (Resign.reduced A)ᵀ)⁻¹ *
        Resign.reduced A) := by
    ext i j
    by_cases h : i = j <;> simp [extend,Resign.project,h]
  rw [he,sub_mulVec,one_mulVec,extend_mul,← mulVec_mulVec,hz,mulVec_zero,sub_zero]

theorem orth_image (A : Mat ℚ m n) : orth (image A) = kernel Aᵀ := by
  ext x
  rw [kernel_iff]
  change (∀ y ∈ image A, x ⬝ᵥ y = 0) ↔ (extend A)ᵀ *ᵥ x = 0
  rw [mulVec_transpose]
  constructor
  · intro h
    funext j
    exact h _ (image_iff.mpr ⟨Pi.single j 1,by simp [Matrix.col]; rfl⟩)
  intro h y hy
  obtain ⟨z,rfl⟩ := image_iff.mp hy
  rw [dotProduct_mulVec,h,zero_dotProduct]

theorem project_image (A : Mat ℚ m n) (I : Finset (Fin m)) :
    project (image A) I = image (Matrix.of fun i j ↦ if i ∈ I then 0 else A i j) := by
  let B := Matrix.of fun i j ↦ if i ∈ I then 0 else A i j
  have he (x : Fin n → ℝ) : hide I (extend A *ᵥ x) = extend B *ᵥ x := by
    ext i
    by_cases hi : i ∈ I <;> simp [hide,extend,mulVec,dotProduct,B,hi]
  ext y
  rw [mem_project,image_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,rfl⟩ := image_iff.mp hz
    exact ⟨x,(he x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,image_iff.mpr ⟨x,rfl⟩,he x⟩

end GroupOptimization.TrimodularIP.RepresentativeCode
