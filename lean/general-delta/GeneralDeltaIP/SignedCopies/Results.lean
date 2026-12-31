import GeneralDeltaIP.SignedCopies.Stack
import GeneralDeltaIP.Lattice.Bits

/-! # From binary word cuts to conformal cuts of signed words

The two splitting formulations in 0fb6a692a7955117 and b2d788c4b9fb8b26
use the same gain direction and the same cutoff. Only the word and
the columns are expanded.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupOptimization.GeneralDeltaIP.Lattice

namespace SignedCopies

variable {N h r a d B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ}

/-- Each positive coordinate is represented by that many active copies.
A zero coordinate keeps one inactive copy. Thus every label survives,
and an inactive copy is still zero after taking a subword. -/
theorem nonnegative_cut (cut : BinarySplitting a d B)
    (hr : r ≤ a) (b : BoundedStack T W d)
    (w : Fin N → ℕ) (p q : Fin r → ℤ) (n : ℕ)
    (ht : T *ᵥ (fun i ↦ (w i : ℤ)) = 0)
    (hq : q ⬝ᵥ p = 1) (hw : W *ᵥ (fun i ↦ (w i : ℤ)) = (n : ℤ) • p) (hn : B < n) :
    ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ T *ᵥ v = 0 ∧
      W *ᵥ v = (j : ℤ) • p ∧ ∀ i, 0 ≤ v i ∧ v i ≤ (w i : ℤ) := by
  let u := fun i ↦ (w i : ℤ)
  let z := Bits.expand w u
  have hz (i) : z i = 0 ∨ z i = 1 := by
    unfold z Bits.expand
    split <;> simp
  have he : Bits.collect w z = u := Bits.collect_expand fun _ ↦ ⟨by simp [u], le_rfl⟩
  have hh := b.copies (Bits.label_surjective w)
  obtain ⟨y, j, hj, hjn, hy, hyw, hsub⟩ := cut _ _ hr hh z p q n hz
    (by rw [Bits.mulVec, he]; exact ht) hq (by rw [Bits.mulVec, he]; exact hw) hn
  rw [Bits.mulVec] at hy hyw
  refine ⟨Bits.collect w y, j, hj, hjn, hy, hyw, Bits.count_bounds (Bits.allowed_iff.mpr ?_)⟩
  intro i
  have hi := Bits.expand_bounds (w := w) (x := u) (fun _ ↦ le_rfl) i
  exact ⟨(hsub i).1, (hsub i).2.trans hi.2⟩

/-- Use a unit even at a zero coordinate, so reorientation preserves rank. -/
def direction (z : ℤ) : ℤ := if z < 0 then -1 else 1

theorem unit (z : ℤ) : |direction z| = 1 := by
  unfold direction
  split <;> simp

theorem restore (z : ℤ) : direction z * (z.natAbs : ℤ) = z := by
  rw [direction, Int.natCast_natAbs]
  split
  · rw [abs_of_neg ‹_›, neg_one_mul, neg_neg]
  · rw [abs_of_nonneg (by omega), one_mul]

theorem conform {z t : ℤ} (ht : 0 ≤ t ∧ t ≤ (z.natAbs : ℤ)) :
    min 0 z ≤ direction z * t ∧ direction z * t ≤ max 0 z := by
  rw [direction]
  split <;> simp only [neg_one_mul, one_mul] <;> omega

end SignedCopies

open SignedCopies

theorem signedCopies : SignedCopies := by
  intro a d B cut N h r T W hr b u p q n ht hq hw hn
  let s := fun i ↦ direction (u i)
  let w := fun i ↦ (u i).natAbs
  have hs : ∀ i, |s i| = 1 := fun i ↦ SignedCopies.unit _
  have he : (fun i ↦ s i * (w i : ℤ)) = u := funext fun i ↦ restore (u i)
  obtain ⟨v, j, hj, hjn, hv, hvw, hvb⟩ := nonnegative_cut cut hr (b.reorient hs) w p q n
    (by rw [orient_mul, he, ht]) hq (by rw [orient_mul, he, hw]) hn
  rw [orient_mul] at hv hvw
  exact ⟨_, j, hj, hjn, hv, hvw, fun i ↦ conform (hvb i)⟩

end GroupOptimization.GeneralDeltaIP.Gain
