import GeneralDeltaChallenges.FlowEqualityTest
import GeneralDeltaIP.FlowEquality.WickBasic

/-! # Eliminating one character by each orthogonal test -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

open Finset
open scoped Classical

variable {K V J : Type} [Field K] {side : V → Bool} {B : J → V → V → K}

private theorem Test.append {L M : List V} (l : Test side L) (m : Test side M) :
    Test side (L ++ M) := by
  unfold Test at *
  simp only [List.filter_append,List.length_append,l,m]

theorem eliminate (e : J) (S : Finset J) (w : J → K) (L : List V)
    (he : e ∉ S) (nz : w e ≠ 0)
    (eq : ∀ M, Test side M → M.length ≤ 4*S.card → (∀ x ∈ M, Free B L x) →
      ∑ j ∈ insert e S, w j * pf (B j) M = 0) :
    ∃ i ∈ S, ∃ U : List V, U.length ≤ L.length + 4*S.card ∧
      ∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, Free B U x) →
        pf (B e) M = pf (B i) M := by
  induction S using Finset.induction_on generalizing L w with
  | empty =>
    have zero := eq [] rfl (by simp) (by simp)
    simp [nz] at zero
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at eq ⊢
    have small : e ∉ S := fun h ↦ he (mem_insert_of_mem h)
    by_cases same : ∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, Free B L x) →
        pf (B e) M = pf (B i) M
    · exact ⟨i,mem_insert_self ..,L,by omega,same⟩
    push Not at same
    obtain ⟨A,test,short,free,diff⟩ := same
    let w' := fun j ↦ w j * (pf (B j) A - pf (B i) A)
    have nz' : w' e ≠ 0 := mul_ne_zero nz (sub_ne_zero.mpr diff)
    have next (M) (ok : Test side M) (len : M.length ≤ 4*S.card)
        (safe : ∀ x ∈ M, Free B (L ++ A) x) :
        ∑ j ∈ insert e S, w' j * pf (B j) M = 0 := by
      have clean : ∀ x ∈ M, Free B L x := fun x hx j y hy ↦
        safe x hx j y (List.mem_append_left _ hy)
      have zero := eq (A ++ M) (test.append ok) (by rw [List.length_append]; omega)
        (fun x h ↦ (List.mem_append.mp h).elim (free x) (clean x))
      have zero' := eq M ok (by omega) clean
      have prod (j) := wickProduct (B j) A M (fun y hy x hx ↦
        safe x hx j y (List.mem_append_right _ hy))
      have lt : i ∉ insert e S := by
        exact fun h ↦ (mem_insert.mp h).elim (fun h ↦ he (h ▸ mem_insert_self ..)) hi
      have extend : ∑ j ∈ insert e (insert i S), w' j * pf (B j) M =
          ∑ j ∈ insert e S, w' j * pf (B j) M := by
        rw [insert_comm,sum_insert lt]
        simp [w']
      rw [← extend]
      calc
        _ = ∑ j ∈ insert e (insert i S), (w j * pf (B j) (A ++ M) -
              pf (B i) A * (w j * pf (B j) M)) := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [prod]
          unfold w'
          ring
        _ = 0 := by rw [sum_sub_distrib,← mul_sum,zero,zero',mul_zero,sub_zero]
    obtain ⟨j,hj,U,bound,dist⟩ := ih w' (L ++ A) small nz' next
    rw [List.length_append] at bound
    exact ⟨j,mem_insert_of_mem hj,U,by omega,dist⟩

theorem wickTest : WickTest := by
  intro K V J _ _ side B w e nz eq
  have card := card_erase_of_mem (mem_univ e)
  rw [card_univ] at card
  obtain ⟨i,hi,L,small,out⟩ := eliminate (side := side) (B := B) e (univ.erase e) w []
    (notMem_erase _ _) nz (fun M h k _ ↦ by
      rw [insert_erase (mem_univ _)]
      exact eq M h (card ▸ k))
  exact ⟨i,L,(mem_erase.mp hi).1,by simpa [card] using small,out⟩

end GroupOptimization.GeneralDeltaIP.Flow.Wick
