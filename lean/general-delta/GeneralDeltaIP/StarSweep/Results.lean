import GeneralDeltaChallenges.StarSweep
import GeneralDeltaIP.StarPass.Basic
import GeneralDeltaIP.StarRepeat.Results

/-! # Termination of the bounded sweep of failing stars -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Binary StarRepair Subdivision
open scoped Classical

theorem sweep_ok : Sweep := by
  intro N m r D k H a z cap near B
  let L := Cap.rowSpace H
  let W := tension (ZMod 2) a z
  let Y := star a z
  let c := budget D k
  let remaining (T : Finset (Fin m)) :=
    weight (project L (domain Y T)) (project W (domain Y T)) c
  have inv (j : ℕ) :
      let T := sweep H a z B j
      Disjoint T B ∧ T.card ≤ j ∧
        ((failures H a z B T).Nonempty → j + remaining T < D * c) := by
    induction j with
    | zero =>
      rw [sweep]
      refine ⟨by simp,by simp,fun _ ↦ ?_⟩
      rw [zero_add]
      exact (spending L W cap near (domain Y ∅)).2
    | succ j ih =>
      let T := sweep H a z B j
      obtain ⟨dis,size,bound⟩ := ih
      change Disjoint T B at dis
      change T.card ≤ j at size
      rw [sweep]
      dsimp only [step]
      by_cases h : (failures H a z B T).Nonempty
      · rw [dite_eq_left h]
        let v := (failures H a z B T).min' h
        have hv : v ∈ failures H a z B T := min'_mem _ h
        obtain ⟨out,fail⟩ := (mem_filter.mp hv).2
        obtain ⟨hb,ht⟩ := not_or.mp (mt mem_union.mpr out)
        refine ⟨Finset.disjoint_insert_left.mpr ⟨hb,dis⟩,?_,fun _ ↦ ?_⟩
        · rw [card_insert_of_notMem ht]
          exact Nat.succ_le_succ size
        have dirty := mt (pass H a z (domain Y T) v) fail
        obtain ⟨rho_eq,loss_eq⟩ := reindex Y T v L W
        have dec : (fun a b : Fin m ↦ Classical.propDecidable (a = b)) =
            (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
        rw [dec] at rho_eq loss_eq
        have small := (spending L W cap near (domain Y (insert v T))).1
        have less : remaining (insert v T) < remaining T := by
          have drop := improve (project L (domain Y T)) (project W (domain Y T))
            (localSet Y T v) (loss_eq.trans_lt small) dirty
          unfold weight at drop
          rw [rho_eq,loss_eq] at drop
          exact drop
        change j + 1 + remaining (insert v T) < D * c
        have prev : j + remaining T < D * c := bound h
        omega
      rw [dite_eq_right h]
      exact ⟨dis,size.trans (Nat.le_succ _),fun bad ↦ (h bad).elim⟩
  obtain ⟨dis,size,bound⟩ := inv (D * c)
  exact ⟨dis,size,Finset.not_nonempty_iff_eq_empty.mp fun h ↦
    (bound h).not_ge (Nat.le_add_right _ _)⟩

end GroupOptimization.GeneralDeltaIP.StarCode
