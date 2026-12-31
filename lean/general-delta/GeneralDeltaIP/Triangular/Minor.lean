import GeneralDeltaIP.Triangular.Transfer
import GeneralDeltaIP.Flags.Grade
import GeneralDeltaIP.Minors.Basic

/-! # Monotonicity under coordinate minors and replication -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Binary Replication

variable {ι κ : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}
  {C : Set ι} {f : κ → ι}

theorem Lifts.restriction_copies (h : Lifts A U) (f : κ → ι) :
    Restriction A ∅ f (copies U f) := by
  intro y
  rw [mem_copies, ← h.2]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := mem_rowSpace_iff.mp hz
    exact ⟨t, fun _ he => he.elim, rfl⟩
  · rintro ⟨t, _, rfl⟩
    exact ⟨_, cocycle_mem A t, rfl⟩

theorem Lifts.restriction_grade (h : Lifts A U) (C D : Set ι) :
    Restriction A C (Subtype.val : ↥(D \ C) → ι) (Flag.grade U C D) := by
  intro y
  rw [Flag.mem_grade, ← h.2]
  constructor
  · rintro ⟨z, hz, hp, he⟩
    obtain ⟨t, rfl⟩ := mem_rowSpace_iff.mp hz
    exact ⟨t, hp, funext he⟩
  · rintro ⟨t, hp, rfl⟩
    exact ⟨_, cocycle_mem A t, hp, fun _ => rfl⟩

theorem Lifts.restriction_section (h : Lifts A U) (S : Set ι) :
    Restriction A Sᶜ (Subtype.val : S → ι) (sectionSpace U S) := by
  intro y
  rw [mem_sectionSpace, ← h.2]
  constructor
  · rintro ⟨z, hz, hp, rfl⟩
    obtain ⟨t, rfl⟩ := mem_rowSpace_iff.mp hz
    exact ⟨t, fun e he => congrFun hp ⟨e, he⟩, rfl⟩
  · rintro ⟨t, hp, rfl⟩
    exact ⟨_, cocycle_mem A t, funext fun i => hp _ i.property, rfl⟩

variable [Fintype ι] [Fintype κ]

theorem Restriction.tau_le_maxLength (h : Restriction A C f V) :
    tau V ≤ maxLength A := by
  obtain ⟨_, _, _, hk, hl, _⟩ := h.lift_list h.vanishing_zero
  exact hk.trans hl.le_maxLength

theorem tau_copies_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (f : κ → ι) :
    tau (copies U f) ≤ tau U := by
  obtain ⟨_, _, hA, he⟩ := exists_optimal U
  exact (hA.restriction_copies f).tau_le_maxLength.trans_eq he

theorem tau_copies (U : Submodule (ZMod 2) (ι → ZMod 2)) (hf : Function.Surjective f) :
    tau (copies U f) = tau U := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  apply le_antisymm (tau_copies_le _ _)
  exact (congrArg tau (copies_leftInverse U hg).symm).trans_le (tau_copies_le _ g)

theorem tau_project_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) [Fintype S] :
    tau (project U S) ≤ tau U :=
  tau_copies_le U (Subtype.val : S → ι)

theorem tau_sectionSpace_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (S : Set ι) [Fintype S] :
    tau (sectionSpace U S) ≤ tau U := by
  obtain ⟨_, _, hA, he⟩ := exists_optimal U
  exact (hA.restriction_section S).tau_le_maxLength.trans_eq he

theorem tau_grade_le (U : Submodule (ZMod 2) (ι → ZMod 2)) (C D : Set ι)
    [Fintype ↥(D \ C)] : tau (Flag.grade U C D) ≤ tau U := by
  obtain ⟨_, _, hA, he⟩ := exists_optimal U
  exact (hA.restriction_grade C D).tau_le_maxLength.trans_eq he

theorem tau_minor_le (h : Minor U V) : tau V ≤ tau U := by
  rename_i e g
  revert g
  induction h with
  | refl =>
    intro g
    obtain rfl := Subsingleton.elim g e
    exact le_rfl
  | @project κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    exact (tau_project_le V S).trans ih
  | @sectionSpace κ V h S ih =>
    intro g
    have := h.finite
    let := Fintype.ofFinite κ
    exact (tau_sectionSpace_le V S).trans ih

end GroupOptimization.GeneralDeltaIP.Triangular
