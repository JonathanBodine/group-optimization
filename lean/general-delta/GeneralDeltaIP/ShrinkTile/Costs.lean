import GeneralDeltaChallenges.ShrinkTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! # Cost of removing part of a tile from its anchor -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit.TileCost

open Finset

variable {V I : Type} [DecidableEq V] [DecidableEq I] {L : Finset (Finset V)}
  {F : Finset V → ℚ} {M b c : ℚ} {B X Y O : Finset V}

def Paid (L : Finset (Finset V)) (F : Finset V → ℚ) (B : Finset V) (M : ℚ)
    (X : Finset V) (b : ℚ) : Prop :=
  B \ X ∈ L ∧ M - F (B \ X) ≤ b

theorem uncross (r : Reward L F) (M : ℚ) (hx : B \ X ∈ L) (hy : B \ Y ∈ L) :
    B \ (X ∪ Y) ∈ L ∧ B \ (X ∩ Y) ∈ L ∧
      (M - F (B \ (X ∪ Y))) + (M - F (B \ (X ∩ Y))) ≤
        (M - F (B \ X)) + (M - F (B \ Y)) := by
  have h1 : B \ (X ∪ Y) = (B \ X) ∩ (B \ Y) := by
    ext
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have h2 : B \ (X ∩ Y) = (B \ X) ∪ (B \ Y) := by
    ext
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  rw [h1, h2]
  exact ⟨r.inter hx hy, r.union hx hy, by linarith only [r.sup hx hy]⟩

theorem Paid.union (hx : Paid L F B M X b) (hy : Paid L F B M Y c)
    (r : Reward L F) (bound : ∀ S ∈ L, F S ≤ M) : Paid L F B M (X ∪ Y) (b+c) := by
  obtain ⟨hu, hi, h⟩ := uncross r M hx.1 hy.1
  exact ⟨hu, by linarith only [h, hx.2, hy.2, bound _ hi]⟩

theorem Paid.inter (hx : Paid L F B M X b) (hy : Paid L F B M Y c)
    (r : Reward L F) (bound : ∀ S ∈ L, F S ≤ M) : Paid L F B M (X ∩ Y) (b+c) := by
  obtain ⟨hu, hi, h⟩ := uncross r M hx.1 hy.1
  exact ⟨hi, by linarith only [h, hx.2, hy.2, bound _ hu]⟩

theorem Paid.parts (ho : Paid L F B M O b) (r : Reward L F)
    (bound : ∀ S ∈ L, F S ≤ M) {Z : I → Finset V}
    (hz : ∀ i, Paid L F B M (O ∪ Z i) c) (A : Finset I) :
    Paid L F B M (O ∪ A.biUnion Z) (b + A.card * c) := by
  induction A using Finset.induction_on with
  | empty => simpa using ho
  | @insert i A fresh ih =>
    have eq : O ∪ (Z i ∪ A.biUnion Z) = (O ∪ Z i) ∪ (O ∪ A.biUnion Z) := by
      ext
      simp only [mem_union]
      tauto
    rw [biUnion_insert, eq, card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, ← add_assoc, add_comm _ c]
    exact (hz i).union ih r bound

end GroupOptimization.GeneralDeltaIP.PolyHit.TileCost
