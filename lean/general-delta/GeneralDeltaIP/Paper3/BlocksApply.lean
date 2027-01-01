import GeneralDeltaChallenges.Paper3BlocksAlgorithm
import GeneralDeltaIP.Paper3.Blocks
import GeneralDeltaIP.Paper3.BlocksSearch

/-!
# Correctness and termination of the deterministic rank-one loops
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


namespace Code

variable {I E K W J : Type}

variable [Field K] [Fintype I] [Fintype E]

theorem eliminate_ok (a : I → W) (b : E → W) (M : Matrix I E K)
    (U V : Finset W) (fuel : ℕ) (enough : M.rank < fuel) :
    ∃ N U' V' n, Eliminate a b M U V N U' V' n ∧
      (eliminate a b M U V fuel).out = retain N a b := by
  induction fuel generalizing M U V with
  | zero => omega
  | succ fuel ih =>
    rw [eliminate]
    cases pick : first (openEntry a b M U V) with
    | none => exact ⟨M,U,V,0,.stop (fun i e ↦ first_none pick (i,e)),rfl⟩
    | some z =>
      obtain ⟨i,e⟩ := z
      have h : Gap a b M U V i e := first_some (P := openEntry a b M U V) pick
      have drop : (sweep M i e).rank < M.rank := reduce_rank h.1
      obtain ⟨N,U',V',n,run,eq⟩ := ih (sweep M i e) (insert (a i) U) (insert (b e) V)
        (by omega)
      exact ⟨N,U',V',n+1,.more h run,eq⟩

variable [Fintype J]

theorem apply_ok (M : Matrix I E K) (p : I → E) (t : J → E → W)
    (X : Finset J) (fuel : ℕ) (enough : X.card ≤ fuel) :
    Batch (fun j i ↦ t j (p i)) t M X (applyTests M p t X fuel).out := by
  induction fuel generalizing X with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp (show X.card = 0 by omega)
    exact .start
  | succ fuel ih =>
    rw [applyTests]
    cases pick : first (fun j ↦ j ∈ X) with
    | none =>
      obtain rfl : X = ∅ := Finset.eq_empty_of_forall_notMem (first_none pick)
      exact .start
    | some j =>
      have mem := first_some pick
      have past := ih (X.erase j) (by rw [Finset.card_erase_of_mem mem]; omega)
      let A := (applyTests M p t (X.erase j) fuel).out
      obtain ⟨N,U,V,n,h,eq⟩ := eliminate_ok (fun i ↦ t j (p i)) (t j) A ∅ ∅
        (Fintype.card I + 1) (Nat.lt_succ_of_le (Matrix.rank_le_card_height A))
      have step := Batch.next (j := j) (Finset.notMem_erase _ _) past h
      rw [Finset.insert_erase mem,← eq] at step
      exact step

theorem combine_ok [Fintype W] (M : Matrix I E K) (p : I → E) (P : Set E) (s : J → W → Set E)
    (D : J → Set W) (t : J → E → Option W) :
    Groups M p (fun j ↦ checked P (s j) (D j)) t (combine M p P s D t).out := by
  let Q j := checked P (s j) (D j)
  refine ⟨fun X ↦ (applyTests (inputGroup M Q X) p t X (Fintype.card J)).out,?_,?_⟩
  · intro X _
    have eq : inputGroup M Q X = rect M Set.univ (groupAt Q X) := by
      ext i e
      by_cases he : profile Q e = X <;> simp [inputGroup,groupAt,show pattern Q e = profile Q e from rfl,he]
    dsimp only
    rw [eq]
    exact apply_ok _ _ _ _ _ (Finset.card_le_univ _)
  ext i e
  simp [combine,assemble,profile,pattern,Q]

end Code

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
