import GeneralDeltaChallenges.UnitPotentials
import GeneralDeltaIP.WiredSheet.Read
import GeneralDeltaIP.Pulse.Results

/-! # A disjoint family of positive words at the peaks

A unit step cannot join a negative integral height to a positive
one. Hence the entire set of peaks is coherent. Apply the pulse
criterion both to this set and to each singleton, and use grounding
to ensure that every singleton gives a nonzero word.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix
open scoped Classical

namespace Wiring.UnitLevels

variable {V : Type} {N h A : ℕ} {D : Wiring V N} {T : Matrix (Fin h) (Fin N) ℤ}
  {B : Finset (Fin N)} {p : V → ℝ}

theorem rise (level : D.UnitLevels B p) (core : D.Core B) {v w} (arc : D.Arc v w) :
    p w = p v + 1 := by
  obtain ⟨nv, _, i, step⟩ := arc
  have eq := level.2.2 i (core.outside step nv)
  rw [step.read level.1] at eq
  linarith

private theorem one_le (level : D.UnitLevels B p) {v} (pos : 0 < p v) : 1 ≤ p v := by
  obtain ⟨z, eq⟩ := level.2.1 v
  rw [eq] at pos ⊢
  have pos' : 0 < z := by exact_mod_cast pos
  exact_mod_cast (show (1 : ℤ) ≤ z by omega)

private theorem binary [Fintype V] (level : D.UnitLevels B p) (core : D.Core B)
    (X : Finset V) (peaks : ∀ v ∈ X, D.Peak p v) :
    ∀ i, (∑ v ∈ X, D.pulse v) i = 0 ∨ (∑ v ∈ X, D.pulse v) i = 1 := by
  have coh : D.graph.Coherent X := by
    constructor
    · intro v hv _ mem
      have pos : 0 < p (D.rev v) := (peaks _ mem).1
      linarith [level.1 v, (peaks v hv).1]
    intro v hv w adj mem
    rcases adj with arc | arc
    · exact (peaks v hv).2 w arc
    have pos : 0 < p (D.rev w) := (peaks _ mem).1
    linarith [level.rise core arc, level.1 w, level.one_le pos, (peaks v hv).1]
  have nn (i) : 0 ≤ D.read p i := by
    by_cases hi : i ∈ B
    · exact (core.zero p hi).ge
    rw [level.2.2 i hi]
    exact zero_le_one
  obtain ⟨_, _, _, bin⟩ := pulseWords D X coh
    (fun v hv ↦ allowed level.1 nn (peaks v hv).1)
    (fun v hv w arc ↦ ((peaks v hv).2 w arc).elim)
  exact bin

private theorem word [Fintype V] (level : D.UnitLevels B p) (rep : D.Represents T B)
    (ground : D.Grounded A) {v : V} (peak : D.Peak p v) :
    PositiveWord T univ (D.pulse v) := by
  let f : V → ℝ := fun w ↦ (if w = v then 1 else 0) - (if D.rev w = v then 1 else 0)
  have odd : D.Odd f := fun w ↦ by simp [f]
  have eq : D.read f = realGain (D.pulse v) := by
    ext i
    simp [read, f, realGain, pulse]
  refine ⟨by simp [On], ?_, ?_, ?_⟩
  · simpa using level.binary rep.1 {v} (by simpa using peak)
  · have ker := (rep.2.2 _).mpr ⟨0, f, fun _ _ ↦ rfl, mulVec_zero _, odd,
      (zero_add _).symm⟩
    have cast : realMatrix T *ᵥ realGain (D.pulse v) = realGain (T *ᵥ D.pulse v) :=
      funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec T _ j).symm
    rw [eq, cast] at ker
    simpa [realGain, funext_iff] using ker
  intro zero
  have ne : D.rev v ≠ v := fun fix ↦ peak.1.ne' (level.1.zero fix)
  obtain ⟨_, _, bound⟩ := groundAnchors D ground v
  have small := bound f odd 0 le_rfl (fun i _ ↦ by simp [eq, zero, realGain])
  norm_num [f, ne] at small

end Wiring.UnitLevels

theorem unitPeaks : UnitPeaks := by
  intro N h c A V _ D T B p rep ground level limit
  let e := (Fintype.equivFin ↥(D.peaks p)).symm
  have peak (v) (hv : v ∈ D.peaks p) : D.Peak p v := (mem_filter.mp hv).2
  have bound := limit _ (fun j ↦ D.pulse (e j))
    (fun j ↦ level.word rep ground (peak _ (e j).property)) (by
      intro i
      rw [e.sum_comp (fun v ↦ D.pulse v.val i)]
      have bin := level.binary rep.1 _ peak i
      rw [Finset.sum_apply, ← sum_attach] at bin
      exact bin.elim (fun eq ↦ eq.trans_le zero_le_one) (fun eq ↦ eq.le))
  simpa using bound

end GroupOptimization.GeneralDeltaIP.Gain
