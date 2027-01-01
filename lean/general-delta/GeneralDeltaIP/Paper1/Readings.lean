import GeneralDeltaChallenges.Paper1Slices
import GeneralDeltaIP.PanelRead.Code

/-! # Integral filters for the two sets of branch readings

The same signed adjugate determines the translate, both right sides and
the test that each numerator is an integral multiple of the determinant.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Pivot

open Gain.Panel.PivotRead GeneralDeltaIP.Normal Certificates
open private extend from GeneralDeltaIP.PanelRead.Pivot

variable {D : Gain.Panel} {k L i : ℕ} (h : D.Valid k L) (s : Vec ℤ D.j)

def den : ℤ := (block h.full).det.natAbs
def lift : Vec ℤ D.J.n := ∑ j, Pi.single (cols h.full j) (scaled h s j)
def num (A : Mat ℤ i D.J.n) :=
  A.submatrix id (cols h.full) *ᵥ scaled h s

def integral (A : Mat ℤ i D.J.n) :=
  den h • recover h s A = num h s A

theorem pos : 0 < den h := by
  unfold den
  exact_mod_cast Int.natAbs_pos.mpr (nonsingular h.full)

theorem times (A : Mat ℤ i D.J.n) : A *ᵥ lift h s = num h s A :=
  extend h s A

theorem scaled_rhs : D.A *ᵥ lift h s = den h • D.rhs s := by
  rw [times,num]
  change block h.full *ᵥ scaled h s = _
  rw [scaled,mulVec_mulVec,IP.Lattice.numerator,Matrix.mul_smul,mul_adjugate,smul_smul,
    Int.sign_mul_self,smul_mulVec,one_mulVec]
  rfl

theorem orig : D.H *ᵥ lift h s = den h • D.b ∧ D.P *ᵥ lift h s = den h • s := by
  have e := scaled_rhs h s
  rw [D.mul_A,Gain.Panel.rhs] at e
  constructor
  · exact funext fun j ↦ by simpa using congrFun e (Fin.castAdd D.j j)
  exact funext fun j ↦ by simpa using congrFun e (Fin.natAdd D.p j)

theorem cancel {x y : Vec ℤ i} (e : den h • x = den h • y) : x = y :=
  funext fun j ↦ mul_left_cancel₀ (pos h).ne' (congrFun e j)

variable {s}

theorem realized {x} (e : D.H *ᵥ x = D.b) (v : D.P *ᵥ x = s)
    (A : Mat ℤ i D.J.n) (r : ∀ z, D.A *ᵥ z = 0 → A *ᵥ z = 0) :
    integral h s A ∧ A *ᵥ x = recover h s A := by
  have a : D.A *ᵥ x = D.rhs s := by rw [D.mul_A,e,v]; rfl
  have eq := recover_eq h s A r x a
  refine ⟨?_,eq.symm⟩
  have hh := r (lift h s - den h • x) (by rw [mulVec_sub,scaled_rhs,mulVec_smul,a,sub_self])
  rw [mulVec_sub,times,mulVec_smul,sub_eq_zero] at hh
  rw [integral,eq,hh]

theorem reverse (t : integral h s D.J.T) (w : integral h s D.J.W) {x}
    (a : D.J.T *ᵥ x = recover h s D.J.T) (b : D.J.W *ᵥ x = recover h s D.J.W) :
    D.H *ᵥ x = D.b ∧ D.P *ᵥ x = s := by
  have e : D.A *ᵥ (den h • x - lift h s) = 0 := by
    apply (h.same _).mpr
    constructor
    · rw [mulVec_sub,mulVec_smul,times,a,sub_eq_zero]; exact t
    rw [mulVec_sub,mulVec_smul,times,b,sub_eq_zero]; exact w
  rw [mulVec_sub,mulVec_smul,scaled_rhs,sub_eq_zero] at e
  have he := cancel h e
  rw [D.mul_A,Gain.Panel.rhs] at he
  exact ⟨funext fun j ↦ by simpa using congrFun he (Fin.castAdd D.j j),
    funext fun j ↦ by simpa using congrFun he (Fin.natAdd D.p j)⟩

def point (s : Vec ℤ D.j) : Vec ℚ D.J.n := (den h : ℚ)⁻¹ • intVec ℚ (lift h s)

theorem project (A : Mat ℤ i D.J.n) (b : Vec ℤ i) (e : A *ᵥ lift h s = den h • b) :
    overQ A *ᵥ point h s = intVec ℚ b := by
  have hn : (den h : ℚ) ≠ 0 := by exact_mod_cast (pos h).ne'
  rw [point,mulVec_smul,← castVec,e,show intVec ℚ (den h • b) = (den h : ℚ) • intVec ℚ b
    by ext; simp [intVec],inv_smul_smul₀ hn]

end Pivot

end GroupOptimization.GeneralDeltaIP.Paper.S1
