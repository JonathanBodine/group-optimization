import GeneralDeltaIP.AstraWalks.Coords

/-! # Programming the signed-potential LP -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Balance

open Matrix

namespace Code

open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {J : Ω → Job}


def input (J : Job) := ((model J.graph).reindex (rows J).e (cols J).e).input

theorem lhs (h : SP E (fun i ↦ (J i).data)) :
    SP E (fun i ↦ (rows (J i)).table (fun r ↦ (cols (J i)).weights (entries (J i).graph r))) := by
  refine tab h (fun i r ↦ (cols (J i)).weights (entries (J i).graph r)) ?_ ?_ ?_ ?_
  · refine h.snd.len.vec fun F l e ↦ ((size h).pull l).vector fun _ d k ↦ ?_
    have a := edgeKey (E := F) (J := fun i ↦ J i.1) (e := fun i ↦ i.2) e
    exact (unitAt (a.pull d) k).negQ.congr fun _ ↦ by simp [entries]
  · refine h.fst.vec fun _ l v ↦ ((size h).pull l).vector fun _ d k ↦ ?_
    have a := coord (h.pull l) v v
    exact (unitAt (a.pull d) k).negQ.congr fun _ ↦ by simp [entries]
  · refine h.fst.vec fun _ l v ↦ (h.snd.len.pull l).vec fun F d e ↦ ?_
    have data := (h.pull l).pull d
    have a := edgeKey (E := F) (J := fun i ↦ J i.1.1) (e := fun i ↦ i.2) e
    refine (size data).vector fun _ b k ↦ ?_
    have g := positive (data.pull b) ((v.pull d).pull b) (e.pull b) k
    have q := unitAt (a.pull b) k
    exact (g.subQ (q.addQ q)).congr fun _ ↦ by simp [entries,two_mul]
  refine h.fst.vec fun _ l v ↦ (h.snd.len.pull l).vec fun F d e ↦ ?_
  have data := (h.pull l).pull d
  have a := edgeKey (E := F) (J := fun i ↦ J i.1.1) (e := fun i ↦ i.2) e
  refine (size data).vector fun _ b k ↦ ?_
  have g := positive (data.pull b) ((v.pull d).pull b) (e.pull b) k
  have q := unitAt (a.pull b) k
  exact (g.negQ.subQ (q.addQ q)).congr fun _ ↦ by simp [entries,two_mul]

theorem rhs (h : SP E (fun i ↦ (J i).data)) :
    SP E (fun i ↦ (rows (J i)).weights (model (J i).graph).b) := by
  refine tab h (fun i r ↦ .rat ((model (J i).graph).b r : ℚ)) ?_ ?_ ?_ ?_
  · exact h.snd.len.vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp [model]
  · exact h.fst.vec fun F _ _ ↦ (Run.oneQ F).negQ.congr fun _ ↦ by simp [model]
  · exact h.fst.vec fun _ l _ ↦ (h.snd.len.pull l).vec fun F _ _ ↦
      (Run.zeroQ F).congr fun _ ↦ by simp [model]
  exact h.fst.vec fun _ l _ ↦ (h.snd.len.pull l).vec fun F _ _ ↦
    (Run.zeroQ F).congr fun _ ↦ by simp [model]

theorem obj (h : SP E (fun i ↦ (J i).data)) :
    SP E (fun i ↦ (cols (J i)).weights (model (J i).graph).c) := by
  let N i := Numbering.fin (J i).n
  refine NumberLP.sumTable (fun i ↦ Numbering.fin (J i).m) (fun i ↦ (N i).prod (N i))
    (fun i c ↦ .rat ((model (J i).graph).c c : ℚ)) ?_ ?_
  · exact h.snd.len.vec fun F _ _ ↦ (Run.oneQ F).negQ.congr fun _ ↦ by simp [model]
  exact (h.fst.mul h.fst).vec fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ by simp [model]

theorem invoke {src : Ω → Value} (seed : Binary src (fun _ ↦ Seed.seed true))
    (h : Binary src (fun i ↦ (J i).data)) :
    Binary src (fun i ↦ input (J i)) := by
  have m := Binary.map seed h fun _ d ↦ lhs (J := J) d
  have b := Binary.map seed h fun _ d ↦ rhs (J := J) d
  have c := Binary.map seed h fun _ d ↦ obj (J := J) d
  exact seed.pair (m.pair (b.pair c))

end Code
end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
