import GeneralDeltaChallenges.TerminalPivot
import GeneralDeltaIP.TerminalNear.Basic

/-! # The two cosets of a hyperplane and the chosen projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

theorem twice (x : K) : x + x = 0 := by
  simpa only [add_smul,one_smul,zero_smul] using
    congrArg (fun a : ZMod 2 ↦ a • x) (double_zero 1)

theorem minus_eq (x : K) : -x = x := neg_eq_of_add_eq_zero_left (twice x)

theorem one_point (hx : x ∈ lin {e}) : x = 0 ∨ x = e := by
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
  by_cases zero : r = 0
  · exact .inl (by rw [zero,zero_smul])
  exact .inr (by rw [nz_one zero,one_smul])

theorem Hyper.bit [Fintype K] (hyp : Hyper S Q H) (he : e ∈ outside S H) :
    ∃ χ : K →ₗ[ZMod 2] ZMod 2, ∀ x ∈ whole S Q, χ x = 0 ↔ x ∈ H := by
  have full : whole S H = whole S Q :=
    le_antisymm (sup_le hyp.sub le_sup_right) (sup_le_sup hyp.public_le le_rfl)
  have dim := hyp.hyper
  unfold rk at dim
  rw [← full] at dim ⊢
  exact Near.functional he.1 he.2 dim.le

theorem Hyper.cross [Fintype K] (hyp : Hyper S Q H) (he : e ∈ outside S H)
    (hx : x ∈ outside S H) : x + e ∈ H := by
  obtain ⟨χ,hχ⟩ := hyp.bit he
  have ne (z) (hz : z ∈ outside S H) : χ z = 1 :=
    nz_one (mt (hχ z (Near.member hz.1)).mp hz.2)
  apply (hχ _ ((whole S Q).add_mem (Near.member hx.1) (Near.member he.1))).mp
  rw [map_add,ne x hx,ne e he,double_zero]

theorem choosePivot : ChoosePivot := by
  intro K _ _ _ S Q H e hyp he
  obtain ⟨χ,hχ⟩ := hyp.bit he
  have ne (z) (hz : z ∈ outside S H) : χ z = 1 :=
    nz_one (mt (hχ z (Near.member hz.1)).mp hz.2)
  let p := (LinearMap.id : K →ₗ[ZMod 2] K) + χ.smulRight e
  have val (x : K) : p x = x + χ x • e := rfl
  have fixes : ∀ x ∈ H, p x = x := by
    intro x hx
    rw [val,(hχ x (hyp.sub hx)).mpr hx,zero_smul,add_zero]
  have shifts : ∀ x ∈ outside S H, p x = x + e := by
    intro x hx
    rw [val,ne x hx,one_smul]
  refine ⟨p,hyp,he,fixes,shifts,le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [val]
    have mem := (whole S Q).add_mem hx ((whole S Q).smul_mem (χ x) (Near.member he.1))
    apply (hχ _ mem).mp
    rw [map_add,map_smul,ne _ he,smul_eq_mul,mul_one,double_zero]
  · exact fun x hx ↦ ⟨x,hyp.sub hx,fixes x hx⟩
  · intro x hx
    have eq := LinearMap.mem_ker.mp hx.2
    rw [val] at eq
    rw [eq_neg_of_add_eq_zero_left eq,minus_eq]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  · apply Submodule.span_le.mpr
    exact Set.singleton_subset_iff.mpr ⟨Near.member he.1,LinearMap.mem_ker.mpr
      ((shifts e he).trans (twice e))⟩

end GroupOptimization.GeneralDeltaIP.Terminal
