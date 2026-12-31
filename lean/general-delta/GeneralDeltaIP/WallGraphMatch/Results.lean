import GeneralDeltaChallenges.WallGraphQuota

/-! # Recursively cutting off a pair of terminals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem matchMarks_of_halve (split : Halve) : MatchMarks := by
  intro M V _ a b X S A d n low connected sub many
  induction n generalizing S A with
  | zero =>
    exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    have enough : 2 ≤ quota d n := Nat.le_mul_of_pos_right _ (by positivity)
    have large : (d+2)*quota d n ≤ A.ncard := by
      unfold quota at many ⊢
      rw [pow_succ] at many
      convert many using 1
      ring
    obtain ⟨P,Q,left,right,apart,hp,hq,mp,mq⟩ :=
      split a b X S A d _ low connected sub (by omega) large
    obtain ⟨R,disj,info⟩ := ih Q (Q ∩ A) hq Set.inter_subset_left mq
    refine ⟨Fin.cons P R,?_,?_⟩
    · intro i j ne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (ne rfl).elim
      · rename_i j
        simpa using apart.mono_right (info j).1
      · rename_i i
        simpa using apart.symm.mono_left (info i).1
      rename_i i j
      simpa using disj (show i ≠ j from fun e ↦ ne (congrArg Fin.succ e))
    intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro left (And.intro hp (enough.trans mp))
    | succ i =>
      obtain ⟨incl,tied,marks⟩ := info i
      simp only [Fin.cons_succ]
      exact ⟨incl.trans right,tied,marks.trans
        (Set.ncard_le_ncard (fun _ h ↦ ⟨h.1,h.2.2⟩))⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
