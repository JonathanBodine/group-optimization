import GeneralDeltaIP.AstraPotentials.Lift

/-! # Compiling the two-sided intervals and projecting the answer -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box

variable {Ω : Type} {E : Env Ω} {Z : Ω → ℤ} {m : Ω → ℕ}
    {J : Ω → Part} {P : Ω → Pairs} {X : ∀ i, List (P i).expand.Point}

theorem pairCode (z : SP E (fun i ↦ .rat (Z i))) :
    SP E (fun i ↦ .integerVector (pairKey (Z i))) := by
  refine Run.fixedVector (n := 3) (v := fun i j ↦ .rat (pairKey (Z i) j)) ?_
  intro j
  fin_cases j
  · exact z
  · exact z.negQ.congr fun _ ↦ by simp [pairKey]
  exact Run.literalInt E 0

theorem lineCode (z : SP E (fun i ↦ .rat (Z i))) (t : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ (line (Z i) (m i)).input) := by
  refine t.vec fun F l j ↦ ?_
  have q : SP F (fun i ↦ .rat ((Z i.1 + (i.2.val:ℤ) : ℤ):ℚ)) :=
    ((z.pull l).addQ j.castQ).congr fun _ ↦ by simp
  exact (pairCode q).both (j.both (Run.literalInt F 0))

theorem expandCode (a : SP E (fun i ↦ (J i).data)) :
    SP E (fun i ↦ (J i).expand.data) := by
  have t := a.snd.snd.fst
  have x : SP E (fun i ↦ .vec (J i).s fun j ↦ ((J i).expand.T j).input) := by
    refine t.len.vec fun _ l j ↦ ?_
    have p := (t.pull l).get (i := fun i ↦ i.2) j
    exact lineCode p.fst p.snd
  exact a.fst.both (a.snd.fst.both (x.both a.snd.snd.snd))

theorem inputCode (a : SP E (fun i ↦ (P i).input)) :
    SP E (fun i ↦ (P i).expand.input) := by
  refine a.fst.both (Q := fun _ _ ↦ True) ?_
  refine a.snd.len.vec fun F l j ↦ ?_
  exact expandCode (E := F) (J := fun i ↦ (P i.1).block i.2)
    ((a.snd.pull l).get (i := fun i ↦ i.2) j)

theorem outputCode (x : SP E (fun i ↦ .list (P i).expand.code (X i))) :
    SP E (fun i ↦ .list (P i).code ((X i).map (P i).forget)) := by
  refine Run.listMap (x := X) (e := fun i ↦ (P i).expand.code)
    (f := fun i ↦ (P i).forget) (d := fun i ↦ (P i).code) x ?_
  intro F l j
  exact j.len.vec fun _ r a ↦ ((j.pull r).get (i := fun i ↦ i.2) a).fst

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
