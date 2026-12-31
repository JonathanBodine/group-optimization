import GeneralDeltaIP.FarmRound.Extend
import GeneralDeltaIP.CubeDegree.Expansion

/-! # Testing a selected label on sets of rounding coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube

open Finset
open scoped Classical

open Stable Stable.Clause GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic Matrix GroupSFM GroupSFM.Machine

variable {n s p q k : ℕ} {F : Farm n s} {select : Site.Selector}
  {y : Fin n → ℤ} {H : Type} [AddCommGroup H] {γ : ∀ i, Fin (F.N i) → H} {a : H}

variable {i : Fin s} {t : Bits} {b : Fin n → Bool}

def ones {m : ℕ} (x : Fin m → ℤ) : Finset (Fin m) := univ.filter (fun j ↦ x j = 1)

def readGain (F : Farm n s) (γ : ∀ i, Fin (F.N i) → H) (x : F.Word) : H :=
  ∑ j, ∑ u ∈ ones (x j), γ j u

def decideSet (S : Finset (Fin n)) : Fin n → Bool := fun j ↦ decide (j ∈ S)

theorem bits_decide (S : Finset (Fin n)) : Tested.bits (decideSet S) = S := by
  ext v
  simp [Tested.bits,decideSet]

theorem decide_bits (b : Fin n → Bool) : decideSet (Tested.bits b) = b := by
  funext v
  simp [Tested.bits,decideSet]

def passes (F : Farm n s) (select : Site.Selector) (y : Fin n → ℤ)
    (γ : ∀ i, Fin (F.N i) → H) (a : H) (S : Finset (Fin n)) :=
  readGain F γ (word F select y (decideSet S)) = a

theorem readGain_eq {z : Fin n → ℤ} {x : F.Word} (hx : F.accepts z x)
    (γ : ∀ i, Fin (F.N i) → H) : readGain F γ x = F.gain γ x := by
  refine sum_congr rfl fun j _ ↦ ?_
  unfold ones Gain.label
  rw [sum_filter]
  refine sum_congr rfl fun u _ ↦ ?_
  rcases (hx j).1.binary u with h | h <;> simp [h]

theorem checkable [Fintype H] (size : Fintype.card H ≤ k) :
    Stable.Polynomial.Checkable k 3 (passes F select y γ a) := by
  refine .test (fun S ↦ readGain F γ (word F select y (decideSet S))) a size ?_ (fun _ ↦ Iff.rfl)
  apply PolyHit.Degree.sum (s := univ)
    (f := fun j S ↦ ∑ u ∈ ones (word F select y (decideSet S) j), γ j u)
  intro j _
  let U := fun k ↦ match F.path j k with
    | none => (∅ : Finset (Fin n))
    | some (i, _) => {i}
  apply PolyHit.localDegree (univ.biUnion U)
  · have small (k) : (U k).card ≤ 1 := by unfold U; split <;> simp
    exact card_biUnion_le.trans ((sum_le_sum fun k _ ↦ small k).trans (by simp))
  intro P Q same
  simp only [word_eq]
  suffices localBits (F.path j) (decideSet P) = localBits (F.path j) (decideSet Q)
    by rw [this]
  funext k
  cases h : F.path j k with
  | none => simp [localBits, h]
  | some a =>
    obtain ⟨i, b⟩ := a
    have mem : i ∈ univ.biUnion U := mem_biUnion.mpr ⟨k, mem_univ _, by simp [U, h]⟩
    simp [localBits, decideSet, h, same i mem]

def decode (F : Farm n s) (select : Site.Selector) (y : Fin n → ℤ)
    (r : Reply (Fin n)) : F.Bid :=
  ⟨r.ok ∧ ready F select y (decideSet r.chosen), word F select y (decideSet r.chosen)⟩

theorem decode_answer (ok : F.Valid) (sel : SelGood select) (pack : F.Packed q)
    {r : Reply (Fin n)}
    (ans : Bonus.answer (scheme F select y) (passes F select y γ a) r) :
    F.RoundAnswer select y γ a (decode F select y r) := by
  constructor
  · rintro ⟨h,good⟩
    have acc := (ready_iff ok sel).mp good
    exact ⟨⟨_,acc⟩,(readGain_eq acc γ).symm.trans (ans.1 h)⟩
  intro leg d hd
  have acc : F.accepts (roundAt y d) (word F select y d) := hd.1
  have h := (ready_iff ok sel).mpr acc
  have pass : passes F select y γ a (Tested.bits d) := by
    unfold passes
    rw [decide_bits,readGain_eq acc]
    exact hd.2
  obtain ⟨yes,hi⟩ := ans.2 _ pass
  have ge : total F select y d ≤ total F select y (decideSet r.chosen) := by
    rw [total_eq ok sel leg pack, total_eq ok sel leg pack]
    exact add_le_add_right hi _
  have good : ready F select y (decideSet r.chosen) := by
    by_contra bad
    exact (strict ok sel leg h bad).not_ge ge
  refine ⟨⟨yes,good⟩,?_⟩
  exact (price_eq ok sel leg h).le.trans (ge.trans (price_eq ok sel leg good).ge)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube
