import GeneralDeltaIP.Paper1.Window

/-! # Affine translation and bounds in the issued local system -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Normalize.Window

variable {I : Box} {D g : ℕ} (a : Window I D g)

def shifted : Labelling.{0} I.N :=
  ⟨I.L.m,I.L.G,I.L.add,I.L.e,I.L.γ,I.L.r - evaluate I.L.γ a.lo⟩

def source : Source I.N :=
  ⟨a.B.p,a.B.H,a.B.H *ᵥ (a.x - a.lo),a.shifted,a.u,price D g a.w,2 + ∑ i, (a.u i).toNat⟩

theorem orth : Binary.dual (Cap.rowSpace a.B.H) = I.space := by
  rw [a.B.eq,Binary.dual_dual]

theorem equations (y : Vec ℤ I.N) : a.B.H *ᵥ y = a.B.H *ᵥ (a.x-a.lo) ↔
    intVec ℚ (a.lo + y) - I.a.val ∈ I.space := by
  have e : intVec ℚ (a.lo + y) - I.a.val =
      intVec ℚ (y - (a.x-a.lo)) + (intVec ℚ a.x - I.a.val) := by
    ext
    simp only [intVec,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
    ring
  rw [e,I.space.add_mem_iff_left a.valid.1,← a.orth,Cap.dual_rowSpace]
  change _ ↔ overQ a.B.H *ᵥ intVec ℚ (y - (a.x-a.lo)) = 0
  rw [Box.cast_mul,mulVec_sub,← sub_eq_zero]
  simp [intVec,funext_iff,mulVec_sub]
  norm_cast

theorem label (y : Vec ℤ I.N) :
    Gain.label a.source.L.γ y = a.source.L.r ↔ evaluate I.L.γ (a.lo+y) = I.L.r := by
  change evaluate I.L.γ y = I.L.r - evaluate I.L.γ a.lo ↔ _
  rw [eq_sub_iff_add_eq,add_comm]
  simp [evaluate,add_zsmul,Finset.sum_add_distrib]

theorem translated (y : Vec ℤ I.N) :
    a.source.feasible y ↔ y ∈ Set.Icc 0 a.u ∧ I.Feasible (a.lo + y) := by
  rw [Source.feasible,Box.Feasible,a.label]
  apply and_congr_right
  intro h
  rw [and_iff_right (a.within h)]
  exact and_congr (a.equations y) Iff.rfl

theorem nonneg : 0 ≤ a.u := a.inside.1.trans a.inside.2

theorem valid_source (h : I.Promised D g) : a.source.Valid D g (constant D g) := by
  refine ⟨a.B.full,?_,h.2.2,a.nonneg,fun i ↦ (a.width i).trans (Int.ofNat_le.mpr (small ..)),
    by change 2 ≤ 2 + ∑ i, (a.u i).toNat; omega,?_⟩
  · change Cap.rho (Cap.rowSpace a.B.H) ≤ D
    rw [a.B.eq,Cap.rho_dual]
    exact Cap.rho_le_iff.mpr h.2.1
  intro j
  have b : (a.u j).toNat ≤ ∑ i, (a.u i).toNat :=
    Finset.single_le_sum (f := fun i ↦ (a.u i).toNat) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  change a.u j < ((2 + ∑ i, (a.u i).toNat : ℕ) : ℤ)
  omega

theorem localized : I.localized D g a.x a.w a.lo a.source :=
  ⟨a.inside,a.nonneg,fun i ↦ (a.width i).trans_eq (by simp [delta,mul_assoc]),
    fun _ ↦ a.within,a.orth,rfl,a.translated,
    fun y z hy hz ↦ price_lt a.u a.w a.lo y z hy hz a.width⟩

end Normalize.Window

end GroupOptimization.GeneralDeltaIP.Paper.S1
