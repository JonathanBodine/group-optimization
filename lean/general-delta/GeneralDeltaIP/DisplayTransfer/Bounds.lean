import GeneralDeltaChallenges.DisplayTransfer
import GeneralDeltaIP.Supplied.Bounds
import GeneralDeltaIP.ThinTransport.Results
import GeneralDeltaIP.Complement.Basic

/-! # Size and correctness of the two complements

For a nonregular comparison we first compute a chart for its own
space. This bounds the branch entries even if its given rows are
large. Its original presentation is used for the factor calls.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Comparison

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {F : Comparison} {E : Encoding} {D g k j r q : ℕ} {z : Value}
    {U : Matrix (Fin F.h) (Fin F.n) ℤ} {P : Matrix (Fin j) (Fin F.n) ℤ}
    {W : Matrix (Fin r) (Fin F.n) ℤ} {K : Matrix (Fin q) (Fin F.n) ℤ}

def capJoint (D k : ℕ) := jointBound D k * D

def capStack (D k : ℕ) := max D (capJoint D k * (D * (capJoint D k).factorial^k))

def maxEntry (C : ℕ) := C.factorial*C

def package (F : Comparison) (z : Value) (P : Matrix (Fin j) (Fin F.n) ℤ)
    (W : Matrix (Fin r) (Fin F.n) ℤ) : Gain.Panel :=
  ⟨⟨F.n,F.h,r,F.L,F.T,W,0,0,0,z⟩,F.p,j,F.H,F.b,P⟩

theorem Close.capJoint_le (h : F.Close E D g k z) : rho F.joint ≤ capJoint D k := by
  have le := (max_le_iff.mp (Intersection.distanceBound _ _ _ h.near)).2
  exact le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.cap) h.small)

theorem Close.few (h : F.Close E D g k z) (hu : rowSpace U = rowSpace F.T)
    (hp : Additional F.H U P) :
    j ≤ k := by
  have hi : Presents F.H (rowSpace F.H) := ⟨h.full,rfl⟩
  have he : Presents (stack F.H P) (rowSpace F.H ⊔ rowSpace F.T) := ⟨hp.full,by rw [hp.span,hu]⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace F.H) (rowSpace F.T)
  have hn := h.near
  unfold Binary.distance at hn
  have := hi.dim
  have := he.dim
  omega

theorem Close.fewGains (h : F.Close E D g k z) (hs : rowSpace K = F.joint)
    (hw : Additional F.T K W) :
    r ≤ k := by
  have hi : Presents F.T (rowSpace F.T) := ⟨h.basis,rfl⟩
  have he : Presents (stack F.T W) (rowSpace F.H ⊔ rowSpace F.T) :=
    ⟨hw.full,by rw [hw.span,hs,sup_eq_right.mpr (show rowSpace F.T ≤ F.joint from le_sup_right)]; rfl⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace F.H) (rowSpace F.T)
  have hn := h.near
  unfold Binary.distance at hn
  have := hi.dim
  have := he.dim
  omega

theorem Close.valid (h : F.Close E D g k z) (hu : rowSpace U = rowSpace F.T)
    (he : ∀ a i, |U a i| ≤ (maxEntry D : ℤ))
    (hp : Additional F.H U P) (hs : rowSpace K = F.joint) (hw : Additional F.T K W) :
    (F.package z P W).Valid k (maxEntry D) := by
  refine ⟨h.few hu hp,?_,hp.full,fun x ↦ ?_⟩
  · obtain ⟨s,rfl⟩ := hp.selected
    exact fun i j ↦ he (s i) j
  change Fin F.n → ℤ at x
  change stack F.H P *ᵥ x = 0 ↔ F.T *ᵥ x = 0 ∧ W *ᵥ x = 0
  have eq : rowSpace (stack F.H P) = rowSpace F.T ⊔ rowSpace W := by
    rw [← Complement.stack_space,hw.span,hs,sup_eq_right.mpr
      (show rowSpace F.T ≤ F.joint from le_sup_right),hp.span,hu]
    rfl
  constructor
  · intro hx
    exact ⟨int_combined_kernel_mono (le_sup_left.trans (eq.ge.trans le_sup_left)) hx hx,
      int_combined_kernel_mono (le_sup_right.trans (eq.ge.trans le_sup_left)) hx hx⟩
  exact fun hx ↦ int_combined_kernel_mono eq.le hx.1 hx.2

end GroupOptimization.GeneralDeltaIP.Gain.Comparison
