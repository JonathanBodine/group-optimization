import GeneralDeltaChallenges.TerminalFive
import GeneralDeltaIP.TerminalPivot.Basic

/-! # Counting points in the union of two binary planes -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Five

open Module
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {B P R : Submodule (ZMod 2) K} {w : K}

theorem card (B : Submodule (ZMod 2) K) : (B : Set K).ncard = 2 ^ rk B := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  change Fintype.card ↥B = _
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rfl

theorem smaller (dim : rk B = 3) (sub : P ≤ B) (proper : P ≠ B) : rk P ≤ 2 := by
  by_contra! high
  exact proper (Submodule.eq_of_le_of_finrank_le sub
    (show rk B ≤ rk P by omega))

theorem extend (dim : rk B = 3) (plane : rk P = 2)
    (more : P ≤ R) (le : R ≤ B) (ne : R ≠ P) : R = B := by
  by_contra out
  have low := smaller dim le out
  exact ne (Submodule.eq_of_le_of_finrank_le more (low.trans plane.ge)).symm

theorem union_planes (dim : rk B = 3) (ps : P ≤ B) (rs : R ≤ B)
    (pd : rk P = 2) (rd : rk R = 2) (ne : P ≠ R) :
    ((P : Set K) ∪ (R : Set K)).ncard = 6 := by
  have full : P ⊔ R = B := by
    apply extend dim pd le_sup_left (sup_le ps rs)
    intro eq
    apply ne
    exact (Submodule.eq_of_le_of_finrank_le (le_sup_right.trans eq.le)
      (show rk P ≤ rk R by omega)).symm
  have sum : rk (P ⊔ R) + rk (P ⊓ R) = rk P + rk R :=
    Submodule.finrank_sup_add_finrank_inf_eq P R
  rw [full] at sum
  have inter : rk (P ⊓ R) = 1 := by omega
  have ci : ((P : Set K) ∩ (R : Set K)).ncard = 2 := by
    change (↑(P ⊓ R) : Set K).ncard = 2
    rw [card, inter, pow_one]
  have count := Set.ncard_union_add_ncard_inter (P : Set K) (R : Set K)
  rw [ci,card,card,pd,rd] at count
  omega

theorem other (P : Submodule (ZMod 2) K) (dim : 2 ≤ rk P) (w : K) :
    ∃ x ∈ P, x ≠ 0 ∧ x ≠ w := by
  by_contra! no
  have sub : (P : Set K) ⊆ {0,w} := by
    intro x hx
    by_cases eq : x = 0
    · exact .inl eq
    exact .inr (no x hx eq)
  have high : 2^2 ≤ (P : Set K).ncard := by
    rw [card]
    exact Nat.pow_le_pow_right (by decide) dim
  have small := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le ..)
  rw [Set.ncard_singleton] at small
  omega

omit [Fintype K] in
theorem covered (sub : (B : Set K) ⊆ (P : Set K) ∪ (R : Set K)) : B ≤ P ∨ B ≤ R := by
  by_cases left : B ≤ P
  · exact .inl left
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp
    (show ¬ (B : Set K) ⊆ (P : Set K) from left)
  have rx := (sub hx).resolve_left nx
  right
  intro y hy
  rcases sub hy with py | ry
  · rcases sub (B.add_mem hx hy) with pxy | rxy
    · exact (nx ((P.add_mem_iff_left py).mp pxy)).elim
    exact (R.add_mem_iff_right rx).mp rxy
  exact ry

end GroupOptimization.GeneralDeltaIP.Terminal.Five
