import GeneralDeltaChallenges.EnvelopeGuess
import GeneralDeltaIP.EnvelopeError.Results
import GeneralDeltaIP.EnvelopeTags.Results
import GeneralDeltaIP.EnvelopeSlices.Results

/-! # Bounding the exceptional vertices by charging the non-light slices -/

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Module Subdivision BinaryCode
open scoped Classical

theorem sparseSlices : SparseSlices := sparseSlices_of sparseTags

private theorem count {m : ℕ} {S : Finset (Fin m)} (f : ↥S → ℕ) :
    3 * S.card ≤ (∑ i, f i) + 3 * #{i | f i ≤ 2} := by
  calc
    _ = ∑ _i : ↥S, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (f i + 3 * (if f i ≤ 2 then 1 else 0)) := by
      refine sum_le_sum fun i _ ↦ ?_
      split <;> omega
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id]

private theorem budget {d t b : ℕ} (h : t + d ≤ b) : 2^d + t ≤ 2^b := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  clear h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_add, pow_succ]
    have pos : 0 < 2 ^ (t + d) := by positivity
    omega

theorem badBound_of (small : LightBound) : BadBound := by
  intro r n m b A a c W cost
  let S := bad A a c (learned A W)
  obtain ⟨h, good, load⟩ := sparseSlices (a ∘ order A) (c ∘ order A) S
  have eq : tension (ZMod 2) (a ∘ order A) (c ∘ order A) = W.map (takeKeys A) := by
    unfold W tension
    rw [← LinearMap.range_comp]
    rfl
  rw [eq] at load
  let weight := fun i ↦ (nz (takeKeys A (diff (ZMod 2) a c (h i)))).card
  change (∑ i, weight i) + 2 * finrank (ZMod 2) (W.map (takeKeys A)) ≤
    2 * ((keys A).card + S.card) at load
  have lower : 3 * S.card ≤ (∑ i, weight i) + 3 * (light A a c h).card := count weight
  obtain ⟨_, _, dim, key⟩ := errorSpace A W
  have upper := small A a c h good
  change (light A a c h).card ≤ 4 * 2 ^ finrank (ZMod 2) (miss A W) at upper
  have pay : 2 ^ finrank (ZMod 2) (miss A W) + Binary.deficit (space A) W ≤ 2 ^ b := by
    rw [dim]
    exact budget cost
  change S.card ≤ _
  omega

end GroupOptimization.GeneralDeltaIP.Envelope
