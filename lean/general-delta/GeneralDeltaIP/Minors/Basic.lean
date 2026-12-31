import GeneralDeltaChallenges.Minors
import GeneralDeltaIP.Regularity.Closure

/-! # Iterated projection and section on changing label sets -/

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation

namespace Minor

variable {K ι κ η : Type} [Field K] {U : Submodule K (ι → K)}
  {V : Submodule K (κ → K)} {W : Submodule K (η → K)}

theorem trans (h : Minor U V) (g : Minor V W) : Minor U W := by
  induction g with
  | refl => exact h
  | project _ S ih => exact ih.project S
  | sectionSpace _ S ih => exact ih.sectionSpace S

theorem finite [Finite ι] (h : Minor U V) : Finite κ := by
  induction h with
  | refl => infer_instance
  | project _ S ih | sectionSpace _ S ih => exact Subtype.finite

theorem dual [e : Fintype ι] [f : Fintype κ] (h : Minor U V) :
    Minor (Binary.dual U) (Binary.dual V) := by
  revert f
  induction h with
  | refl =>
    intro f
    obtain rfl := Subsingleton.elim f e
    exact .refl
  | @project κ V h S ih =>
    intro f
    have := h.finite
    let := Fintype.ofFinite κ
    rw [dual_project]
    exact (ih (f := this)).sectionSpace S
  | @sectionSpace κ V h S ih =>
    intro f
    have := h.finite
    let := Fintype.ofFinite κ
    rw [dual_sectionSpace]
    exact (ih (f := this)).project S

theorem regularDistance_le [Fintype ι] {X : Submodule (ZMod 2) (ι → ZMod 2)}
    {Y : Submodule (ZMod 2) (κ → ZMod 2)} (h : Minor X Y) :
    regularDistance Y ≤ regularDistance X := by
  induction h with
  | refl => exact le_rfl
  | @project κ V h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (regularDistance_project_le V S).trans ih
  | @sectionSpace κ V h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (regularDistance_sectionSpace_le V S).trans ih

theorem regular [Fintype ι] {X : Submodule (ZMod 2) (ι → ZMod 2)}
    {Y : Submodule (ZMod 2) (κ → ZMod 2)} (h : Minor X Y) (hX : Regular X) :
    Regular Y := by
  have := h.finite
  let := Fintype.ofFinite κ
  exact regularDistance_eq_zero_iff.mp (Nat.eq_zero_of_le_zero
    (h.regularDistance_le.trans_eq hX.zero))

theorem pair_rational {L : Submodule ℚ (ι → ℚ)} {M : Submodule ℚ (κ → ℚ)} (h : Minor L M) :
    ∃ N, PairedMinor L M N := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | project _ S ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,g.project S⟩
  | sectionSpace _ S ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,g.sectionSpace S⟩

theorem pair_binary {L : Submodule ℚ (ι → ℚ)}
    {N : Submodule (ZMod 2) (κ → ZMod 2)} (h : Minor (modTwo L) N) :
    ∃ M, PairedMinor L M N := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | project _ S ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,g.project S⟩
  | sectionSpace _ S ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,g.sectionSpace S⟩

end Minor

namespace PairedMinor

variable {ι κ : Type} {L : Submodule ℚ (ι → ℚ)} {M : Submodule ℚ (κ → ℚ)}
  {N : Submodule (ZMod 2) (κ → ZMod 2)}

theorem rational (h : PairedMinor L M N) : Minor L M := by
  induction h with
  | refl => exact .refl
  | project _ S ih => exact ih.project S
  | sectionSpace _ S ih => exact ih.sectionSpace S

theorem binary (h : PairedMinor L M N) : Minor (modTwo L) N := by
  induction h with
  | refl => exact .refl
  | project _ S ih => exact ih.project S
  | sectionSpace _ S ih => exact ih.sectionSpace S

end PairedMinor

end GroupOptimization.GeneralDeltaIP
