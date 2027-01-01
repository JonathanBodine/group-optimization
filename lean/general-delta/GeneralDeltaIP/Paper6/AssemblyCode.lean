import GeneralDeltaIP.Paper6.Assembly
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.GroupConstrainedIP.TotalUnimodularity

/-! # Array programs for the assignment and the direct-sum response -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.SumBox

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Finset

private def live {n : ℕ} : Answer n → Bool
  | .infeasible => false
  | _ => true

private def infinite {n : ℕ} : Answer n → Bool
  | .unbounded _ _ => true
  | _ => false

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {q : ∀ u, Answer (n u)}

private theorem openReply (hn : SP E fun i ↦ .idx (n i))
    (a : SP E fun i ↦ .ipAnswer (q i)) :
    (SP E fun i ↦ .bit (live (q i))) ∧ (SP E fun i ↦ .bit (infinite (q i))) ∧
    (SP E fun i ↦ .integerVector (point (q i))) ∧ (SP E fun i ↦ .integerVector (ray (q i))) := by
  let pair := fun i ↦ Value.pair (.integerVector (point (q i))) (.integerVector (ray (q i)))
  let pay := fun i ↦ if infinite (q i) then pair i else Value.integerVector (point (q i))
  let val := fun i ↦ Value.pair (.bit (infinite (q i))) (pay i)
  have tag : SP E fun i ↦ .pair (.bit (live (q i))) (if live (q i) then val i else .bit false) :=
    a.congr fun i ↦ by unfold val pay pair; cases q i <;> rfl
  have zero : SP E fun i ↦ .integerVector (0 : Vec ℤ (n i)) :=
    hn.vector fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp
  have v : SP E val :=
    (tag.fst.holds.ite tag.snd ((Run.no E).both zero)).congr fun i ↦ by
      unfold val pay pair; cases q i <;> rfl
  have p : SP E pair :=
    (v.fst.holds.ite v.snd (v.snd.both zero)).congr fun i ↦ by
      unfold pay pair; cases q i <;> rfl
  exact ⟨tag.fst,v.fst,p.fst,p.snd⟩

private theorem valueDot {x y : ∀ u, Vec ℤ (n u)}
    (a : SP E fun i ↦ .integerVector (x i)) (b : SP E fun i ↦ .integerVector (y i)) :
    SP E fun i ↦ .rat ((x i ⬝ᵥ y i : ℤ) : ℚ) :=
  (a.dot b).congr fun i ↦ by simp [dotProduct]

variable {I : Ω → SumBox} {a : ∀ u, (I u).Replies}

def transcript (I : SumBox) (a : I.Replies) : Value :=
  .vec I.count fun j ↦ .ipAnswer (a j)

theorem queryCode (arg : SP E fun i ↦ (I i).input) :
    SP E fun i ↦ .vec (I i).count (fun k ↦ ((I i).request k).input) := by
  have b := arg.snd.snd.snd.len
  have g := arg.snd.fst.fst.len
  refine (b.mul g).vec fun F l k ↦ ?_
  have r := (b.pull l).gridRow (g.pull l) k
  have j := (g.pull l).unpackVertex (b.pull l) k
  have p := (arg.snd.snd.snd.pull l).get r
  have label := (arg.snd.fst.fst.pull l).both ((arg.snd.fst.snd.fst.pull l).both j)
  have v := p.snd
  have body := p.fst.both (v.fst.both (v.snd.fst.both
    (v.snd.snd.both (arg.snd.snd.fst.pull l))))
  refine ((arg.fst.pull l).both (label.both body)).congr fun i ↦ ?_
  change _ = Value.pair _ (.pair (.pair _ (.pair _ (.idx
    ((I i.1).L.e.symm ((I i.1).L.e ((I i.1).tag i.2))).val))) _)
  rw [Equiv.symm_apply_apply]
  rfl

theorem assignmentCode (arg : SP E fun i ↦ (I i).input)
    (out : SP E fun i ↦ transcript (I i) (a i)) :
    SP E fun i ↦ ((I i).assignment (a i)).input := by
  have c := arg.snd.snd.fst
  have b := arg.snd.snd.snd.len
  have g := arg.snd.fst.fst.len
  have n := out.len
  let J := fun i ↦ (I i).assignment (a i)
  have lab : SP E fun i ↦ (J i).L.input := by
    refine arg.snd.fst.fst.both (Q := fun _ _ ↦ True) (Run.both (P := fun _ _ ↦ True) ?_ arg.snd.fst.snd.snd)
    refine n.vec fun F l k ↦ ?_
    refine ((g.pull l).unpackVertex (b.pull l) k).congr fun i ↦ ?_
    change _ = Value.idx ((I i.1).L.e.symm ((I i.1).L.e ((I i.1).tag i.2))).val
    rw [Equiv.symm_apply_apply]
  have mat : SP E fun i ↦ .integerMatrix (J i).sys.T := by
    refine b.vec fun _ l i ↦ (n.pull l).vector fun F t k ↦ ?_
    have r := (b.pull (t.trans l)).gridRow (g.pull (t.trans l)) k
    refine (((i.pull t).eqFin r).ite (Run.oneQ F) (Run.zeroQ F)).congr fun u ↦ ?_
    simp [J,row,Graphic.Grid.row,Matrix.one_apply,apply_ite Value.rat]
  have rhs : SP E fun i ↦ .integerVector (J i).sys.b :=
    b.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [J]
  have lo : SP E fun i ↦ .ends (J i).sys.lower :=
    n.vec fun F _ _ ↦ ((Run.yes F).both (Run.zeroQ F)).congr fun _ ↦ by
      simp [J,Value.endpoint]
  have up : SP E fun i ↦ .ends (J i).sys.upper := by
    refine n.vec fun F l k ↦ ?_
    have tag := (openReply (c.len.pull l) ((out.pull l).get k)).1
    refine ((Run.yes F).both (tag.holds.ite (Run.oneQ F) (Run.zeroQ F))).congr fun i ↦ ?_
    simp only [J,Value.endpoint]
    cases a i.1 i.2 <;> simp [live,pin]
  have cost : SP E fun i ↦ .integerVector (J i).c.num := by
    refine n.vector fun F l k ↦ ?_
    have x := (openReply (c.len.pull l) ((out.pull l).get k)).2.2.1
    exact (valueDot (c.pull l) x).negQ.congr fun _ ↦ by simp [J]
  have den : SP E fun i ↦ .rats (fun k ↦ ((J i).c.den k : ℚ)) :=
    n.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [J]
  exact lab.both (mat.both (rhs.both (lo.both (up.both (cost.both den)))))

theorem escapeCode (arg : SP E fun i ↦ (I i).input)
    (out : SP E fun i ↦ transcript (I i) (a i)) :
    SP E fun i ↦ .integerVector ((I i).escape (a i)) := by
  have n := arg.snd.snd.fst.len
  refine n.vector fun _ l j ↦ ?_
  simp only [escape, Finset.sum_apply, Int.cast_sum]
  refine (out.len.pull l).sumQ fun _ t k ↦ ?_
  have v := (openReply (n.pull (t.trans l)) ((out.pull (t.trans l)).get k)).2.2.2
  exact v.entry (j.pull t)

theorem readCode {t : ∀ i, Vec ℤ (I i).count} (arg : SP E fun i ↦ (I i).input)
    (out : SP E fun i ↦ transcript (I i) (a i)) (ht : SP E fun i ↦ .integerVector (t i)) :
    SP E fun i ↦ .integerVector ((I i).read (a i) (t i)) := by
  have n := arg.snd.snd.fst.len
  refine n.vector fun _ l j ↦ ?_
  simp only [read, Finset.sum_apply, Pi.smul_apply, Int.cast_sum]
  simp only [zsmul_eq_mul, Int.cast_mul]
  refine (out.len.pull l).sumQ fun _ s k ↦ ?_
  have x := (openReply (n.pull (s.trans l)) ((out.pull (s.trans l)).get k)).2.2.1
  exact ((ht.pull (s.trans l)).entry k).mulQ (x.entry (j.pull s))

theorem finishCode {q : ∀ i, Answer (I i).count} (arg : SP E fun i ↦ (I i).input)
    (out : SP E fun i ↦ transcript (I i) (a i)) (reply : SP E fun i ↦ .ipAnswer (q i)) :
    SP E fun i ↦ .ipAnswer ((I i).finish (a i) (q i)) := by
  obtain ⟨has,unb,pt,_⟩ := openReply out.len reply
  have x := readCode arg out pt
  have y := escapeCode arg out
  have test := (Run.zeroQ E).ltQ (valueDot arg.snd.snd.fst y)
  have bd := (Run.yes E).both ((Run.no E).both x)
  have ub := (Run.yes E).both ((Run.yes E).both (x.both y))
  have bad := (Run.no E).both (Run.no E)
  refine (has.holds.ite (unb.holds.ite bad (test.ite ub bd)) bad).congr fun i ↦ ?_
  cases q i with
  | infeasible | unbounded _ _ => rfl
  | optimal t =>
    by_cases h : 0 < (I i).c ⬝ᵥ (I i).escape (a i) <;>
      simp [finish,live,infinite,point,h,Value.ipAnswer]

end GroupOptimization.GeneralDeltaIP.Paper.S6.SumBox
