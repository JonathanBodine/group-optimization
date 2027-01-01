import GeneralDeltaIP.AstraDisk.PartGrid

/-! # Arbitrary realizable terminal partitions -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Border Timed Signal
open scoped Classical

variable {S T : Type} {n m : ℕ} {P : Road n S T}
    {part : Label n → Fin (n+1)} {B : Fin (n+1) → Set (Cell n m)}
    {x : Bits (Fin (n+1))} {z : Bits T}
    {φ ψ : Fin (m+1) → Bits (Fin (n+1))}

variable [Fintype T]

def matching (P : Road n S T) (B : Fin (n+1) → Set (Cell n m)) :=
  layerRules P (offset P) (copies B) (ties B)

lemma matching_terminal (h : matching P B x z φ) (u : Label n) :
    φ (terminal m u).2 (terminal m u).1 = Signal.ends P x z u := by
  rcases u with ⟨i,_|_⟩
  · simp [terminal,Signal.ends,h.1]
  simp [terminal,Signal.ends,h.2.1]

namespace Realization

variable (h : Realization m part B) (hp : path P)
include h hp

lemma constant_block (hw : matching P B x z φ) (j) :
    ∀ u ∈ B j, ∀ v ∈ B j, φ u.2 u.1 = φ v.2 v.1 := by
  apply h.connected j (fun u ↦ φ u.2 u.1)
  · intro i k h₁ h₂
    have ht := hw.2.2.2 (i,k) ⟨j,h₁,h₂⟩
    rw [(values P hp).1] at ht
    exact (show ∀ a b : ZMod 2, a+b = 0 → a = b by decide) _ _ ht
  exact fun i l h₁ h₂ ↦ hw.2.2.1 i l (h.copy h₁ h₂)

lemma matching_iff (surj : Function.Surjective part) :
    (∃ φ, matching P B x z φ) ↔ compatible part (Signal.ends P x z) := by
  constructor
  · rintro ⟨φ,hw⟩ u v eq
    rw [← matching_terminal hw u,← matching_terminal hw v]
    exact h.constant_block hp hw (part v) _ ((h.ends _ u).mpr eq) _ ((h.ends _ v).mpr rfl)
  intro comp
  choose label pick using surj
  let f := Signal.ends P x z ∘ label
  have end_value (u : Label n) :
      paint B part f (terminal m u).2 (terminal m u).1 = Signal.ends P x z u := by
    rw [h.paint_mem f (show ((terminal m u).1,(terminal m u).2) ∈ B (part u)
      from (h.ends _ u).mpr rfl)]
    exact comp _ _ (pick _)
  refine ⟨paint B part f,?_,?_,fun _ _ hc ↦ h.paint_copy f hc,?_⟩
  · funext i
    simpa [terminal,Signal.ends] using end_value (i,false)
  · funext i
    simpa [terminal,Signal.ends] using end_value (i,true)
  rintro j ⟨i,hl,hr⟩
  rw [(values P hp).1,h.paint_mem f hl,h.paint_mem f hr]
  exact (show ∀ a : ZMod 2, a+a = 0 by decide) _

lemma matching_unique (surj : Function.Surjective part) (hw : matching P B x z φ)
    (hw' : matching P B x z ψ) : φ = ψ := by
  funext l i
  have block {k j} (hi : (i,k) ∈ B j) : φ k i = ψ k i := by
    obtain ⟨u,rfl⟩ := surj j
    have ht := (h.ends _ u).mpr rfl
    exact (h.constant_block hp hw _ _ hi _ ht).trans ((matching_terminal hw u).trans
      ((matching_terminal hw' u).symm.trans (h.constant_block hp hw' _ _ ht _ hi)))
  induction l using Fin.induction with
  | zero => rw [hw.1,hw'.1]
  | succ l ih =>
    by_cases hm : ∃ j, (i,l.succ) ∈ B j
    · exact block hm.choose_spec
    have hc : (i,l) ∈ copies B := fun j hj ↦ False.elim (hm ⟨j,hj⟩)
    rw [← hw.2.2.1 i l hc,← hw'.2.2.1 i l hc,ih]

end Realization

theorem forbiddenPartitions : ForbiddenPartitions := by
  rintro n m S T _ P hp good _ part surj split B h ⟨sol,quiet⟩
  have projected (z) : ∃! x, ∃ φ, matching P B x z φ := by
    simp_rw [h.matching_iff hp surj]
    exact sol z
  obtain ⟨x,z,φ,hw,nz⟩ := layerNonzero good (h.notThrough split) projected
    (fun _ _ _ _ ↦ h.matching_unique hp surj)
  exact nz (quiet x z ((h.matching_iff hp surj).mp ⟨φ,hw⟩))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
