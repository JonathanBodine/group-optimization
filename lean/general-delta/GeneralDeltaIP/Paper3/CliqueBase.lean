import GeneralDeltaIP.Paper3.CliqueBall

/-!
# The first two cases of the spanning-clique bound
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

variable {M E : Type} [Fintype M] [DecidableEq M] [Fintype E]
    {A : Mat M E} {U : Space E}

omit [Fintype M] [DecidableEq M] [Fintype E] in
theorem light_columns : Covered A (fun e ↦ wt (A.col e) ≤ 2) 0 :=
  ⟨⊥,by simp,fun e h ↦ ⟨0,Submodule.zero_mem _,by simpa using h⟩⟩

theorem zero_flag (shows : Shows U A) (full : Complete A) (h : nonregularity U = 0)
    (e : E) : wt (A.col e) ≤ 2 := by
  by_contra! high
  have := step shows full e high
  omega

theorem one_flag (shows : Shows U A) (full : Complete A) (h : nonregularity U ≤ 1) :
    Covered A (fun _ ↦ True) 6 := by
  let P e := 3 ≤ wt (A.col e)
  by_cases all : ∀ e, ¬ P e
  · exact light_columns.mono (fun e _ ↦ Nat.le_of_not_gt (all e)) (Nat.zero_le _)
  push Not at all
  obtain ⟨c,hc⟩ := all
  have outside (e f : E) (he : P e) :
      (support (A.col f) \ support (A.col e)).ncard ≤ 2 := by
    obtain ⟨hs,hf⟩ := erase_block shows full (support (A.col e))
    have hstep := step shows full e he
    have light := zero_flag hs hf (by omega) f
    rwa [colMap_col,wt_restrict,compl_compl] at light
  have dist (e f : E) (he : P e) (hf : P f) : wt (A.col e + A.col f) ≤ 4 := by
    rw [weight_add]
    exact Nat.add_le_add (outside f e hf) (outside e f he)
  have core : ∃ S : Set M, S.ncard ≤ 4 ∧
      ∀ e, P e → (support (A.col e + A.col c) \ S).ncard ≤ 2 := by
    by_cases narrow : ∀ e, P e → wt (A.col e + A.col c) ≤ 2
    · exact ⟨∅,by simp,by simpa [wt] using narrow⟩
    push Not at narrow
    obtain ⟨f,hf,hfc⟩ := narrow
    let T := support (A.col f + A.col c)
    refine ⟨T,dist f c hf hc,?_⟩
    intro e he
    let S := support (A.col e + A.col c)
    have eq : (S \ T).ncard + T.ncard = (T \ S).ncard + S.ncard :=
      (Set.ncard_sdiff_add_ncard S T).trans (by
        rw [Set.union_comm]
        exact (Set.ncard_sdiff_add_ncard T S).symm)
    have di : (S \ T).ncard + (T \ S).ncard ≤ 4 := by
      unfold S T
      rw [← weight_add,add_add_add_comm,twice,add_zero]
      exact dist e f he hf
    have u : S.ncard ≤ 4 := dist e c he hc
    have v : 2 < T.ncard := hfc
    change (S \ T).ncard ≤ 2
    omega
  obtain ⟨S,hs,hco⟩ := core
  have high := cover_sparse (A.col c) S hco
  apply (light_columns.union high).mono _ (by omega)
  exact fun e _ ↦ le_or_gt _ _

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
