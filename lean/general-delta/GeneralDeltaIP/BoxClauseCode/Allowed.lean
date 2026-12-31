import GeneralDeltaIP.BoxClauseCode.Edges

/-! # Checking individual bits against both signs and all partners -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box.RoundCode

open GroupSFM.Machine
open Clause (Literal)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {C : ∀ i, System (Fin (n i))} {t : ∀ i, Fin (n i) → ℤ}
    {u : ∀ i, Literal (Fin (n i))} {x : Ω → ℤ}

private theorem partner (arg : SP E (fun i ↦ data (C i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i)))
    (value : SP E (fun i ↦ .rat (x i))) :
    SP E (fun i ↦ .bit (decide (∀ j, edge (C i) (u i) j →
      x i + low (t i) j ≤ (C i).bound (u i) j))) := by
  let R := fun i ↦ WalkLP.states (n i)
  let P := fun i j ↦ edge (C i) (u i) j → x i + low (t i) j ≤ (C i).bound (u i) j
  refine ((WalkLP.statesCount floors.len).all (R := fun i j ↦ P i ((R i).e j)) ?_).iff
    fun i ↦ ?_
  · intro F l j
    have q := WalkLP.atKey (E := F) (fun i ↦ R i.1) j
    have yes := edgeCode (floors.len.pull l) (arg.pull l) (key.pull l) q
    have bound := boundCode (arg.pull l) (key.pull l) q
    have sum := (value.pull l).addQ (lowCode (floors.pull l) q)
    exact (yes.imp (sum.leQ bound)).iff fun _ ↦ by unfold P; norm_cast
  exact ⟨fun h j ↦ by simpa only [Equiv.apply_symm_apply] using h ((R i).e.symm j),
    fun h j ↦ h _⟩

private theorem sideCode (s : Bool) (arg : SP E (fun i ↦ data (C i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .bit (decide (
      act s (option (t i) (u i)) ≤ (C i).upper ((u i).1,s) ∧
      ∀ j, edge (C i) ((u i).1,s) j →
        act s (option (t i) (u i)) + low (t i) j ≤ (C i).bound ((u i).1,s) j))) := by
  have p := WalkLP.nodeKey (WalkLP.nodeParts floors.len key).1 s
  have upper := WalkLP.atWeight (fun i ↦ WalkLP.states (n i))
    (c := fun i ↦ (C i).upper) arg.snd.fst p
  have value : SP E (fun i ↦ .rat (act s (option (t i) (u i)) : ℤ)) := by
    cases s
    · exact (optionCode floors key).negQ.congr fun _ ↦ by simp [act]
    exact optionCode floors key
  exact ((value.leQ upper).conj (partner arg floors p value)).iff fun _ ↦ by norm_cast

theorem acceptsCode (arg : SP E (fun i ↦ data (C i)))
    (gridData : SP E (fun i ↦ .integerVector (t i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i))))
    (key : SP E (fun i ↦ (WalkLP.states (n i)).key (u i))) :
    SP E (fun i ↦ .bit (decide (accepts (C i) (t i) (u i)))) := by
  have sides := (sideCode false arg floors key).conj (sideCode true arg floors key)
  refine ((oddCode gridData floors key).conj sides).iff fun i ↦ ?_
  unfold accepts
  apply and_congr_right
  intro _
  exact ⟨fun h ↦ ⟨fun s ↦ by cases s; exact h.1.1; exact h.2.1,
      fun s ↦ by cases s; exact h.1.2; exact h.2.2⟩,
    fun h ↦ ⟨⟨h.1 false,h.2 false⟩,⟨h.1 true,h.2 true⟩⟩⟩

theorem maskCode (arg : SP E (fun i ↦ data (C i)))
    (gridData : SP E (fun i ↦ .integerVector (t i)))
    (floors : SP E (fun i ↦ .integerVector (floor (t i)))) :
    SP E (fun i ↦ (WalkLP.states (n i)).bits (Clause.allowed (rounding (C i) (t i)))) := by
  refine (WalkLP.statesCount gridData.len).vec fun D l j ↦ ?_
  have p := WalkLP.atKey (E := D) (fun i ↦ WalkLP.states (n i.1)) j
  refine (acceptsCode (arg.pull l) (gridData.pull l) (floors.pull l) p).congr fun _ ↦ ?_
  apply congrArg Value.bit
  apply decide_eq_decide.mpr
  rw [Clause.allowed, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

end GroupOptimization.GeneralDeltaIP.Stable.Box.RoundCode
