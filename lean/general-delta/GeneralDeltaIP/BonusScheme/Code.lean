import GeneralDeltaIP.BonusScheme.Balance
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Generating constraints between auxiliary choices and the input bits -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Bonus

open Finset
open scoped Classical

open Clause GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {n m : Ω → ℕ}
    {G : ∀ i, Scheme (n i) (m i)} {L : ∀ i, Finset (Fin (n i)) → Prop}

private theorem conflictCode {x y : ∀ i, Literal (Fin (n i + m i))}
    (data : SP E (fun i => (G i).input))
    (p : SP E (fun i => (Numbering.fin (n i + m i)).node.key (x i)))
    (q : SP E (fun i => (Numbering.fin (n i + m i)).node.key (y i))) :
    SP E (fun i => .bit (decide (conflict (G i) (x i) (y i)))) := by
  have N := data.fst
  have M := data.snd.fst.len
  obtain ⟨v,b⟩ := WalkLP.nodeParts (N.add M) p
  obtain ⟨u,a⟩ := WalkLP.nodeParts (N.add M) q
  have flag := (a.eqFin (WalkLP.side true)).iff (B := fun i => (y i).2 = true)
    fun i => Numbering.binary.e.symm.injective.eq_iff
  refine (N.any (R := fun i l => ∃ j : Fin (m i), (x i).1 = l.castAdd (m i) ∧
    (y i).1 = j.natAdd (n i) ∧ (y i).2 = true ∧ (G i).forbid j (l,(x i).2)) ?_).iff
    fun _ => Iff.rfl
  intro F f l
  have left := (v.pull f).eqFin (j := fun i => i.2.castAdd (m i.1)) l
  have key := (Run.const F 2).packIndex l (b.pull f)
  refine (M.pull f).any (R := fun i j => (x i.1).1 = i.2.castAdd (m i.1) ∧
    (y i.1).1 = j.natAdd (n i.1) ∧ (y i.1).2 = true ∧ (G i.1).forbid j (i.2,(x i.1).2)) ?_
  intro H k j
  have r := k.trans f
  have right := (u.pull r).eqFin (j := fun i => i.2.natAdd (n i.1.1)) ((N.pull r).add j)
  have line := (data.snd.snd.pull r).get (i := fun i => i.2) j
  have test := line.get (i := fun i => (Numbering.fin (n i.1.1)).node.e.symm
    (i.1.2,(x i.1.1).2)) (key.pull k)
  exact ((left.pull k).conj (right.conj ((flag.pull r).conj test))).iff fun i => by simp

theorem clauseCode (data : SP E (fun i => (G i).input)) :
    SP E (fun i => Tested.input (clauses (G i)) (gains (G i))) := by
  have M := data.snd.fst.len
  have N := data.fst
  have count := WalkLP.statesCount (N.add M)
  have w : SP E (fun i => Value.integerVector (gains (G i))) := by
    exact Run.concat (U := fun _ => ℤ) (encode := fun _ a => Value.rat a)
      (x := fun i (_ : Fin (n i)) => 0) (y := fun i => (G i).reward)
      (N.vec fun F _ _ => (Run.zeroQ F).congr fun _ => by simp) data.snd.fst
  refine ((Run.one E).both (Run.oneQ E)).both (Q := fun _ _ => True) ?_
  refine Run.both (P := fun _ _ => True) (Q := fun _ _ => True) ?_ w
  refine Run.both (P := fun _ _ => True) (Q := fun _ _ => True) ?_ ?_
  · refine count.vec fun F _ _ => (Run.yes F).congr fun _ => ?_
    have bool (p : Prop) (d : Decidable p) (h : p) :
        Value.bit true = .bit (@decide p d) := by simp [h]
    apply bool
    exact mem_filter.mpr ⟨mem_univ _,trivial⟩
  refine count.vec fun D f a => (count.pull f).vec fun F k b => ?_
  have x := WalkLP.atKey (E := D) (fun i => (Numbering.fin (n i.1 + m i.1)).node) a
  have y := WalkLP.atKey (E := F) (fun i => (Numbering.fin (n i.1.1 + m i.1.1)).node) b
  have arg := data.pull (k.trans f)
  exact ((conflictCode arg (x.pull k) y).disj
    (conflictCode arg y (x.pull k))).iff fun _ => Iff.rfl

end GroupOptimization.GeneralDeltaIP.Stable.Bonus
