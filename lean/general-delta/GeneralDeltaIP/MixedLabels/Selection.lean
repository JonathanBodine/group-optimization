import GeneralDeltaChallenges.MixedLabels
import GeneralDeltaIP.HighLabels.Moves
import GeneralDeltaIP.RootCount.Results

/-! # Selecting a prescribed number of root moves

The displacement from a tiny trace to m copies of a root differs
from that multiple by at most one in each entry. Applying the opposite
root count with no excluded positions leaves at least m − 2 moves
of the required type. Selecting any subset preserves both lifts.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain

theorem Root.neg {t : Transfer} (ht : Root t) : Root (-t) := by
  refine ⟨fun i ↦ ?_, ?_, neg_ne_zero.mpr ht.2.2⟩
  · simpa using ht.1 i
  simp only [Pi.neg_apply, ← neg_add, ht.2.1, neg_zero]

namespace MixedLabels

variable {G : Type} [AddCommGroup G] {A : Arm G} {m i : ℕ}
  {t s : Transfer} {x u : Fin A.n → ℤ}

theorem select_moves (ht : Root t) (hs : Tiny s) (hi : i + 2 ≤ m)
    (hx : A.Lift x) (tx : x ∘ A.σ = s) (hu : A.Lift u) (tu : u ∘ A.σ = (m : ℤ) • t) :
    ∃ z, A.Lift (x + z) ∧ A.Lift (u - z) ∧ z ∘ A.σ = (i : ℤ) • t := by
  obtain ⟨l, f, atoms, total, mass, _, move⟩ := HighMotion.moves (A := A) hx hu
  have close (j) : |((∑ r, f r (A.σ j) : ℤ) : ℝ) + (m : ℝ) * ((-t) j : ℝ)| ≤ 1 := by
    have ux : u (A.σ j) = (m : ℤ) * t j := congrFun tu j
    have xx : x (A.σ j) = s j := congrFun tx j
    rw [total, ux, xx, Pi.neg_apply]
    push_cast
    rw [show (m : ℝ) * t j - s j + m * -(t j : ℝ) = -(s j : ℝ) by ring, abs_neg]
    exact_mod_cast hs j
  have count := rootCount f A.σ ∅ (-t) 1 m ht.neg zero_le_one
    (fun r j ↦ (atoms r).unit (A.σ j)) (fun r ↦ A.balance _ (atoms r).ker)
    (fun a ↦ by rw [total, mass]) close (by simp)
  let C := opposite f A.σ ∅ (-t)
  have enough : m ≤ 2 + C.card := by
    simp only [card_empty, Nat.cast_zero, zero_add, mul_one] at count
    exact_mod_cast count
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq (show i ≤ C.card by omega)
  refine ⟨_, (move S).1, (move S).2, ?_⟩
  have pure (r) (hr : r ∈ S) : f r ∘ A.σ = t := by
    simpa using (mem_filter.mp (sub hr)).2.1
  funext j
  change (∑ r ∈ S, f r) (A.σ j) = ((i : ℤ) • t) j
  have entry (r) (hr : r ∈ S) : f r (A.σ j) = t j := congrFun (pure r hr) j
  rw [Finset.sum_apply, sum_congr rfl entry, sum_const, size,
    Pi.smul_apply, Nat.cast_smul_eq_nsmul]

end MixedLabels
end GroupOptimization.GeneralDeltaIP.Packing
