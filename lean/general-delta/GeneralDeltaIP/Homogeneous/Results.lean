import GeneralDeltaChallenges.Homogeneous
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Card

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

private def Uniform (d c : ℕ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
    ∀ f : Finset V → Fin c, ∃ T ⊆ S, T.card = m ∧
      ∃ a, ∀ A ⊆ T, A.card = d → f A = a

/-- Color each chosen vertex by the common color of all faces for which
it was the first vertex chosen. -/
private theorem vertexColors {d c : ℕ} (h : Uniform d c) (m : ℕ) :
    ∃ n : ℕ, ∀ {V : Type} [DecidableEq V] (S : Finset V), n ≤ S.card →
      ∀ f : Finset V → Fin c, ∃ T ⊆ S, T.card = m ∧
        ∃ g : V → Fin c, ∀ A ⊆ T, A.card = d+1 → ∃ x ∈ A, f A = g x := by
  induction m with
  | zero =>
    refine ⟨0, fun S _ f ↦ ⟨∅, empty_subset _, rfl, fun _ ↦ f ∅, ?_⟩⟩
    intro A sub card
    have := card_le_card sub
    rw [card_empty] at this
    omega
  | succ m ih =>
    obtain ⟨n, pick⟩ := ih
    obtain ⟨k, thin⟩ := h n
    refine ⟨k+1, ?_⟩
    intro V _ S large f
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨U, us, size, a, same⟩ := thin (S.erase x)
      (by rw [card_erase_of_mem hx]; omega) (fun A ↦ f (insert x A))
    obtain ⟨T, tu, count, g, hit⟩ := pick U size.ge f
    have ts := tu.trans us
    have miss : x ∉ T := fun h ↦ notMem_erase x S (ts h)
    refine ⟨insert x T, insert_subset hx (ts.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem miss, count], fun y ↦ if y = x then a else g y, ?_⟩
    intro A sub card
    by_cases mem : x ∈ A
    · have small : A.erase x ⊆ T := by
        intro y hy
        obtain ⟨ne, hy⟩ := mem_erase.mp hy
        exact (mem_insert.mp (sub hy)).resolve_left ne
      have eq := same _ (small.trans tu) (by rw [card_erase_of_mem mem, card, Nat.add_sub_cancel])
      rw [insert_erase mem] at eq
      exact ⟨x, mem, by simpa using eq⟩
    · have small : A ⊆ T := by
        intro y hy
        exact (mem_insert.mp (sub hy)).resolve_left (fun eq ↦ mem (eq ▸ hy))
      obtain ⟨y, hy, eq⟩ := hit A small card
      have ne : y ≠ x := fun e ↦ mem (e ▸ hy)
      exact ⟨y, hy, by simpa [ne] using eq⟩

private theorem uniform (d c : ℕ) : Uniform d c := by
  induction d with
  | zero =>
    intro m
    refine ⟨m, ?_⟩
    intro V _ S large f
    obtain ⟨T, sub, size⟩ := exists_subset_card_eq large
    exact ⟨T, sub, size, f ∅, fun A _ h ↦ congrArg f (card_eq_zero.mp h)⟩
  | succ d ih =>
    intro m
    obtain ⟨n, pick⟩ := vertexColors ih (c*m+1)
    refine ⟨n, ?_⟩
    intro V _ S large f
    obtain ⟨T, sub, size, g, hit⟩ := pick S large f
    have many : (univ : Finset (Fin c)).card * m < T.card := by
      rw [card_univ, Fintype.card_fin, size]
      exact Nat.lt_succ_self _
    obtain ⟨a, _, big⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := g) (fun _ _ ↦ mem_univ _) many
    obtain ⟨U, us, count⟩ := exists_subset_card_eq big.le
    have ut := us.trans (filter_subset _ _)
    refine ⟨U, ut.trans sub, count, a, ?_⟩
    intro A ha card
    obtain ⟨x, hx, eq⟩ := hit A (ha.trans ut) card
    exact eq.trans (mem_filter.mp (us (ha hx))).2

theorem homogeneous : Homogeneous := by
  intro d c
  induction d with
  | zero =>
    intro m
    refine ⟨m, ?_⟩
    intro V _ S large f
    obtain ⟨T, sub, size⟩ := exists_subset_card_eq large
    refine ⟨T, sub, size, ?_⟩
    intro A _ B _ eq small
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero small),
      card_eq_zero.mp (eq.symm.trans (Nat.eq_zero_of_le_zero small))]
  | succ d ih =>
    intro m
    obtain ⟨k, lower⟩ := ih m
    obtain ⟨n, top⟩ := uniform (d+1) c k
    refine ⟨n, ?_⟩
    intro V _ S large f
    obtain ⟨T, sub, size, a, same⟩ := top S large f
    obtain ⟨U, us, count, agree⟩ := lower T size.ge f
    refine ⟨U, us.trans sub, count, ?_⟩
    intro A ha B hb eq small
    rcases small.eq_or_lt with last | lt
    · exact (same A (ha.trans us) last).trans (same B (hb.trans us) (eq.symm.trans last)).symm
    exact agree A ha B hb eq (Nat.le_of_lt_succ lt)

end GroupOptimization.GeneralDeltaIP.PolyHit
