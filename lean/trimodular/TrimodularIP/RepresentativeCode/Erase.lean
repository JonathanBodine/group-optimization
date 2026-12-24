import TrimodularIP.RepresentativeCode.Equations
import TrimodularIP.RepresentativeCode.Components

/-! # Projection and restriction of a rational column presentation -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

open Sites

def erased (A : Mat ℚ m n) (I : Finset (Fin m)) : Mat ℚ m n :=
  Matrix.of fun i j ↦ if i ∈ I then 0 else A i j

theorem erased_eq (A : Mat ℚ m n) (I : Finset (Fin m)) (x : Fin n → ℝ) :
    extend (erased A I) *ᵥ x = hide I (extend A *ᵥ x) := by
  ext i
  by_cases hi : i ∈ I <;> simp [erased,extend,hide,mulVec,dotProduct,hi]

theorem image_erased (A : Mat ℚ m n) (I : Finset (Fin m)) :
    image (erased A I) = project (image A) I := (project_image A I).symm

def restricted (A : Mat ℚ m n) (I : Finset (Fin m)) :=
  A * Resign.project (erased A I)

theorem image_restricted (A : Mat ℚ m n) (I : Finset (Fin m)) :
    image (restricted A I) = inside (image A) I := by
  ext x
  rw [restricted,image_iff,extend_mul]
  constructor
  · rintro ⟨u,rfl⟩
    rw [← mulVec_mulVec]
    refine ⟨image_iff.mpr ⟨_,rfl⟩,?_⟩
    change hide (I : Set (Fin m)) (extend A *ᵥ (extend (Resign.project (erased A I)) *ᵥ u)) = 0
    rw [← erased_eq,← kernel_iff,← image_project]
    exact image_iff.mpr ⟨_,rfl⟩
  intro h
  obtain ⟨x,rfl⟩ := image_iff.mp h.1
  have hz : hide I (extend A *ᵥ x) = 0 := h.2
  rw [← erased_eq,← kernel_iff,← image_project] at hz
  obtain ⟨y,rfl⟩ := image_iff.mp hz
  exact ⟨y,mulVec_mulVec _ _ _ |>.symm⟩

theorem describes_kernel (A : Mat ℚ m n) : Describes A (kernel A) := by
  intro z
  rw [kernel_iff]
  have h : extend A *ᵥ (fun i ↦ (z i : ℝ)) = fun i ↦ ((A *ᵥ z) i : ℝ) := by
    ext i
    simp [extend,mulVec,dotProduct]
  rw [h]
  simp [funext_iff]

def orthRows (A : Mat ℚ m n) := (Resign.project Aᵀ)ᵀ

theorem describes_image {A : Mat ℚ m n} (hv : UnitSpace (image A)) :
    Describes (orthRows A) (image A) := by
  have e : kernel (orthRows A) = image A := by
    rw [orthRows,← orth_image,image_project,← orth_image,Projection.orth_twice hv.stable]
  exact e ▸ describes_kernel (orthRows A)

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {A : ∀ u, Mat ℚ (m u) (n u)}
    {I : ∀ u, Finset (Fin (m u))}

theorem eraseCode (ha : SP E (fun u ↦ .mat (A u))) (hi : SP E (fun u ↦ .mask (I u)))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (erased (A u) (I u))) := by
  refine ha.len.vec fun _ l hj ↦ (hn.pull l).vector fun D k ht ↦ ?_
  exact (((hi.pull l).mem hj).pull k).iteQ (Run.zeroQ D) ((((ha.pull l).line hj).pull k).entry ht)

theorem restrictCode (ha : SP E (fun u ↦ .mat (A u))) (hi : SP E (fun u ↦ .mask (I u)))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (restricted (A u) (I u))) :=
  ha.matrixMul (Resign.projectProgram (eraseCode ha hi hn) hn) hn

theorem orthRowsCode (ha : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mat (orthRows (A u))) :=
  (Resign.projectProgram (ha.transposed hn) ha.len).transposed ha.len

end GroupOptimization.TrimodularIP.RepresentativeCode
