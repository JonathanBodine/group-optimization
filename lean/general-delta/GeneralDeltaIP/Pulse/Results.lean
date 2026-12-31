import GeneralDeltaChallenges.Wiring

/-! # Literal pulses and odd potentials

The signed indicator of a closed coherent set has binary readings.
Closure rules out decreases on either orientation, and coherence
prevents both orientations from increasing on the same measurement.
Every odd potential is recovered from its positive part by reversal.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

namespace Wiring

variable {V : Type} {N : ℕ} {D : Wiring V N} {X : Finset V}

private def mark (X : Finset V) (v : V) : ℤ := if v ∈ X then 1 else 0

private theorem sum_pulses (D : Wiring V N) (X : Finset V) (i : Fin N) :
    (∑ v ∈ X, D.pulse v) i =
      (mark X (D.dst i) - mark X (D.rev (D.dst i))) -
      (mark X (D.src i) - mark X (D.rev (D.src i))) := by
  simp [Finset.sum_apply, pulse, sum_sub_distrib, mark]

private theorem binary (ok : D.graph.Coherent X) (free : ∀ v ∈ X, ¬ D.Blocked v)
    (closed : ∀ v ∈ X, ∀ w, D.Arc v w → w ∈ X) (i : Fin N) :
    (∑ v ∈ X, D.pulse v) i = 0 ∨ (∑ v ∈ X, D.pulse v) i = 1 := by
  have moving (v) (hv : v ∈ X) : D.rev v ≠ v := fun eq ↦ free v hv (.inl eq)
  have step {u v : V} (edge : D.Goes i u v) (hu : u ∈ X) : v ∈ X :=
    closed u hu v ⟨moving u hu, fun eq ↦ free u hu (.inr ⟨i, v, edge, eq⟩), i, edge⟩
  have forward : D.src i ∈ X → D.dst i ∈ X := step (.inl ⟨rfl, rfl⟩)
  have reverse : D.rev (D.dst i) ∈ X → D.rev (D.src i) ∈ X := step (.inr ⟨rfl, rfl⟩)
  have single (hd : D.dst i ∈ X) (hs : D.rev (D.src i) ∈ X) : False := by
    have ne : D.rev (D.src i) ≠ D.src i := fun eq ↦ moving _ (eq ▸ hs) eq
    have arc : D.Arc (D.src i) (D.dst i) := ⟨ne, moving _ hd, i, .inl ⟨rfl, rfl⟩⟩
    exact ok.2 _ hd _ (Or.inr arc) hs
  rw [sum_pulses]
  unfold mark
  split_ifs <;> first | decide | tauto

end Wiring

theorem pulseWords : PulseWords := by
  intro V _ N D X ok free closed
  let p (v) : ℝ := ((Wiring.mark X v - Wiring.mark X (D.rev v) : ℤ) : ℝ)
  refine ⟨p, ?_, ?_, Wiring.binary ok free closed⟩
  · intro v
    simp [p, D.inv v]
  funext i
  simp only [Wiring.read, p, realGain, Wiring.sum_pulses, Int.cast_sub]

theorem pulseExpansion : PulseExpansion := by
  intro V _ N D p odd
  have recover (v) : max 0 (p v) - max 0 (p (D.rev v)) = p v := by
    rw [odd]
    rcases le_total 0 (p v) with pos | neg
    · rw [max_eq_right pos, max_eq_left (neg_nonpos.mpr pos), sub_zero]
    rw [max_eq_left neg, max_eq_right (neg_nonneg.mpr neg), zero_sub, neg_neg]
  funext i
  simp [Wiring.read, Finset.sum_apply, realGain, Wiring.pulse, mul_sub, sum_sub_distrib,
    mul_ite, recover]

end GroupOptimization.GeneralDeltaIP.Gain
