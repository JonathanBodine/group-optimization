import TrimodularIP.FallbackCode.Interface
import TrimodularIP.SupportCode.Tight

/-! # Padded circuits and row evaluations -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.FallbackCode

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open Representatives Sites UnitBox TrimodularIP.Positive Finset Function
open scoped Classical

variable {m n K : ℕ} {X : UnitBox (Fin m) n} {v u : Point n} {B : Mat ℤ n n}
    {D : Matrix (X.Tight v) (Fin n) ℤ} {H z r : Vec ℤ n} {p : ℤ}
    {x c : Fractions m} {a : Vec ℤ m}

theorem extra_zero {i : Fin m} (hi : ¬ (X.slack v i = 0 ∨ X.slack v i = 1)) (y : Point n) :
    (realMat (Pad.matrix D) *ᵥ y) i = 0 := by
  change realVec (Pad.matrix D i) ⬝ᵥ y = 0
  rw [Pad.zero hi]
  simp

theorem padded_subset {y t : Point n} :
    support (realMat (Pad.matrix D) *ᵥ y) ⊆ support (realMat (Pad.matrix D) *ᵥ t) ↔
      support (realMat D *ᵥ y) ⊆ support (realMat D *ᵥ t) := by
  constructor
  · intro h i hi hz
    exact h (a := i.val) (by rw [mem_support,Pad.same]; exact hi) ((Pad.same i D t).trans hz)
  intro h i hi hz
  by_cases e : X.slack v i = 0 ∨ X.slack v i = 1
  · exact h (a := ⟨i,e⟩) (fun he ↦ hi ((Pad.same ⟨i,e⟩ D y).trans he))
      ((Pad.same ⟨i,e⟩ D t).symm.trans hz)
  exact hi (extra_zero e y)

theorem padded_nonzero {y : Point n} :
    realMat (Pad.matrix D) *ᵥ y ≠ 0 ↔ realMat D *ᵥ y ≠ 0 := by
  have h := padded_subset (D := D) (y := y) (t := 0)
  simpa using not_congr h

theorem padded_elementary {y : Point n} :
    Elementary (columns (Pad.matrix D)) (realMat (Pad.matrix D) *ᵥ y) ↔
      Elementary (columns D) (realMat D *ᵥ y) := by
  constructor
  · intro h
    refine ⟨padded_nonzero.mp h.ne,⟨y,rfl⟩,?_⟩
    rintro _ ⟨z,rfl⟩ hn hs
    exact Set.Subset.antisymm hs (padded_subset.mp
      (h.minimal _ ⟨z,rfl⟩ (padded_nonzero.mpr hn) (padded_subset.mpr hs)).symm.subset)
  intro h
  refine ⟨padded_nonzero.mpr h.ne,⟨y,rfl⟩,?_⟩
  rintro _ ⟨z,rfl⟩ hn hs
  exact Set.Subset.antisymm hs (padded_subset.mpr
    (h.minimal _ ⟨z,rfl⟩ (padded_nonzero.mp hn) (padded_subset.mp hs)).symm.subset)

theorem padded_circuit (hi : HasIdentityRows D) :
    Circuits.Circuit (columns (Pad.matrix D)) (Pad.matrix D *ᵥ r) ↔
    Circuits.Circuit (columns D) (D *ᵥ r) := by
  constructor
  · intro h
    refine ⟨?_,(hi.content r).trans (((Pad.identity hi).content r).symm.trans h.primitive)⟩
    have he := h.elementary
    rw [realVec_mulVec,padded_elementary] at he
    rw [realVec_mulVec]
    exact he
  intro h
  refine ⟨?_,((Pad.identity hi).content r).trans ((hi.content r).symm.trans h.primitive)⟩
  rw [realVec_mulVec,padded_elementary,← realVec_mulVec]
  exact h.elementary

theorem tight_real (b : Point m) (r : Vec ℤ n) :
    b ⬝ᵥ realVec (Pad.matrix D *ᵥ r) = (b ∘ Subtype.val) ⬝ᵥ realVec (D *ᵥ r) := by
  rw [realVec_mulVec,realVec_mulVec,SupportCode.padded_eval]

theorem tight_at (i : X.Tight v) (r : Vec ℤ n) :
    (Pad.matrix D *ᵥ r) i.val = (D *ᵥ r) i := by
  rw [Matrix.mulVec,Pad.tight]; rfl

theorem loose_at {i : Fin m} (hi : ¬ (X.slack v i = 0 ∨ X.slack v i = 1)) (r : Vec ℤ n) :
    (Pad.matrix D *ᵥ r) i = 0 := by
  rw [Matrix.mulVec,Pad.zero hi,zero_dotProduct]

theorem padded_ray (hi : HasIdentityRows D) :
    PositionRay (Pad.matrix D) r ↔ PositionRay D r := by
  rw [PositionRay,PositionRay,padded_circuit hi]
  refine and_congr_right fun _ ↦ ⟨fun h i ↦ (h i.val).trans_eq (tight_at i r),?_⟩
  intro h i
  by_cases e : X.slack v i = 0 ∨ X.slack v i = 1
  · exact (h ⟨i,e⟩).trans_eq (tight_at ⟨i,e⟩ r).symm
  exact (loose_at e r).symm.le

theorem tight_dot (a : Vec ℤ m) (r : Vec ℤ n) :
    a ⬝ᵥ (Pad.matrix D *ᵥ r) = (a ∘ Subtype.val) ⬝ᵥ (D *ᵥ r) := by
  apply Int.cast_injective (α := ℝ)
  rw [← realVec_dot,← realVec_dot,tight_real]
  rfl

end GroupOptimization.TrimodularIP.FallbackCode
