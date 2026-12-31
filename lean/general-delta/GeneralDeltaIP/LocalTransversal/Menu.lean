import GeneralDeltaIP.LocalTransversal.Reward

/-! # Encoding each feasible label and value as an offer

The penalty is the loss from the signed local maximum. Uncrossing
preserves the sum of the two selected scores, so the penalty increase
equals the local slack. The base label cancels the reference total.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.LocalTransversal

open Finset GroupOptimization.Positive
open scoped Classical

variable {G I V : Type} [AddCommGroup G] [Fintype I] [DecidableEq V]

namespace Data

variable (D : Data G I V) (r : ℝ)

def menu : Local.Menu V G I 3 where
  chain i j := slot (D.scope i) j
  base _ := -(∑ i, (D.ref i).1)
  offer i X b p := ∃ a ∈ D.A i X, a.1 = b ∧ p = D.reward r i X - score r a
  defaultLabel i X := (D.best r i X).1

theorem menu_valid : (D.menu r).Valid D.L univ (D.total r) := by
  constructor
  · intro X Y _ _
    rfl
  · exact fun i _ j ↦ ordered_slot _ _ _
  · intro i _ X Y hx hy same
    have eq := D.depends i X hx Y hy (slot_read (D.size i) same)
    have best_eq : D.best r i X = D.best r i Y := by unfold best; simp only [eq]
    simp only [menu, reward, eq, best_eq, and_self]
  · rintro i _ X b p hx ⟨a, ha, _, rfl⟩
    exact sub_nonneg.mpr ((D.best_spec r i hx).2 a ha)
  · intro i _ X hx
    exact ⟨_, (D.best_spec r i hx).1, rfl, (sub_self _).symm⟩
  · rintro i _ X Y b c p q hx hy ⟨x, hx', rfl, rfl⟩ ⟨y, hy', rfl, rfl⟩
    obtain ⟨u, hu, v, hv, eq⟩ := D.uncross i X hx Y hy x hx' y hy'
    refine ⟨_, _, _, _, ⟨u, hu, rfl, rfl⟩, ⟨v, hv, rfl, rfl⟩, congrArg Prod.fst eq, ?_⟩
    have le := D.slack_le r i hx hy
    unfold Local.slack at le ⊢
    linarith [score_eq r eq]

theorem menu_zero : (D.menu r).total univ ∅ = 0 := by
  simp [Local.Menu.total, Local.Menu.value, menu, best_empty]

theorem menu_safe : (D.menu r).Safe D.L univ (D.total r) {0} := by
  intro X hx b p choices hz
  have sum : (∑ i, b i) = ∑ i, (D.ref i).1 := by
    change -(∑ i, (D.ref i).1) + ∑ i, b i ∈ ({0} : Finset G) at hz
    exact (neg_add_eq_zero.mp (mem_singleton.mp hz)).symm
  have pick (i) : ∃ a ∈ D.A i X, a.1 = b i ∧ p i = D.reward r i X - score r a :=
    choices i (mem_univ _)
  choose a ha label loss using pick
  have zero := D.zero X hx a ha (by simp_rw [label]; exact sum)
  rw [sum_congr rfl (fun i _ ↦ loss i), sum_sub_distrib]
  simp only [total, score, ← mul_sum, ← Int.cast_sum, zero, Int.cast_zero, mul_zero,
    sub_zero, le_refl]

end Data

end GroupOptimization.GeneralDeltaIP.Packing.LocalTransversal
