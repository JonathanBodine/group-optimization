import GeneralDeltaIP.Paper6.PotentialLeader

/-! # Selecting and combining the default and exceptional solutions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω}

namespace Component

variable {J : Ω → Component} {x : ∀ i, (J i).Point} {X : ∀ i, List (J i).Point}

theorem gainCode (arg : SP E (fun i ↦ (J i).data)) (p : SP E (fun i ↦ (J i).code (x i))) :
    SP E (fun i ↦ .rat ((J i).gain (x i))) := by
  have costs := sumZ (v := fun i j ↦ ((J i).T j).c ((x i).2 j)) p.snd.len fun _ l k ↦
    (((arg.snd.snd.fst.pull l).get (i := fun i ↦ i.2) k).get
      (i := fun i ↦ (x i.1).2 i.2) ((p.snd.pull l).get (i := fun i ↦ i.2) k)).snd.snd
  exact ((arg.snd.fst.dot p.fst).subQ costs).congr fun i ↦ by simp [gain,dotProduct]

theorem leaderCode (h : ∀ i, 0 < (X i).length)
    (arg : SP E (fun i ↦ (J i).data)) (data : SP E (fun i ↦ .list (J i).code (X i))) :
    SP E (fun i ↦ .idx ((J i).leader (X i) (h i)).val) := by
  refine data.len.selectIndex (R := fun i ↦ (J i).leads (X i))
    (fun i ↦ (J i).leader_exists (X i) (h i)) ?_
  intro F l j
  have first := gainCode (E := F) (J := fun i ↦ J i.1) (x := fun i ↦ (X i.1).get i.2)
    (arg.pull l) ((data.pull l).get (i := fun i ↦ i.2) j)
  refine ((data.len.pull l).all (R := fun i k ↦ (J i.1).gain ((X i.1).get k) ≤
    (J i.1).gain ((X i.1).get i.2)) ?_).iff fun _ ↦ Iff.rfl
  intro G r k
  have second := gainCode (E := G) (J := fun i ↦ J i.1.1) (x := fun i ↦ (X i.1.1).get i.2)
    (arg.pull (r.trans l)) ((data.pull (r.trans l)).get (i := fun i ↦ i.2) k)
  exact (second.leQ (first.pull r)).iff fun _ ↦ Int.cast_le

end Component

namespace Cluster

variable {P : Ω → Cluster} {X : ∀ i, (P i).Stock}

theorem widthsCode (data : SP E (fun i ↦ (P i).stock (X i))) :
    SP E (fun i ↦ Sparse.widths ((P i).widths (X i))) :=
  data.len.vec fun _ l k ↦ ((data.pull l).get (i := fun i ↦ i.2) k).len

theorem readyCode (data : SP E (fun i ↦ (P i).stock (X i))) :
    SP E (fun i ↦ .bit (decide ((P i).ready (X i)))) := by
  refine (data.len.all (R := fun i j ↦ 0 < (P i).widths (X i) j) ?_).iff fun _ ↦ Iff.rfl
  exact fun F l k ↦ (Run.const F 0).lt ((data.pull l).get (i := fun i ↦ i.2) k).len

theorem chooseCode {v : ∀ i, Sparse.Choice ((P i).widths (X i))} (h : ∀ i, (P i).ready (X i))
    (arg : SP E (fun i ↦ (P i).input)) (data : SP E (fun i ↦ (P i).stock (X i)))
    (key : SP E (fun i ↦ Sparse.code ((P i).widths (X i)) (v i))) :
    SP E (fun i ↦ (P i).code ((P i).choose (X i) (h i) (v i))) := by
  refine data.len.vec fun F l j ↦ ?_
  have vals := (data.pull l).get (i := fun i ↦ i.2) j
  have lead := Component.leaderCode (E := F) (J := fun i ↦ (P i.1).part i.2)
    (X := fun i ↦ X i.1 i.2) (fun i ↦ h i.1 i.2) ((arg.snd.pull l).get (i := fun i ↦ i.2) j) vals
  have idx := Sparse.indexCode (E := F) (m := fun i ↦ (P i.1).widths (X i.1) i.2)
    (v := fun i ↦ v i.1 i.2) (j := fun i ↦ (P i.1).first (X i.1) (h i.1) i.2)
    vals.len ((key.pull l).get (i := fun i ↦ i.2) j) lead
  exact vals.get idx

theorem outputCode (h : ∀ i, (P i).ready (X i)) (t : ℕ)
    (arg : SP E (fun i ↦ (P i).input)) (data : SP E (fun i ↦ (P i).stock (X i))) :
    SP E (fun i ↦ .list (P i).code ((P i).output (X i) (h i) t)) := by
  have choices := Sparse.guessCode t (widthsCode data)
  refine choices.listMap (d := fun i ↦ (P i).code) (f := fun i ↦ (P i).choose (X i) (h i)) ?_
  intro F l k
  exact chooseCode (E := F) (P := fun i ↦ P i.1) (X := fun i ↦ X i.1)
    (v := fun i ↦ (Sparse.guesses ((P i.1).widths (X i.1)) t).get i.2)
    (fun i ↦ h i.1) (arg.pull l) (data.pull l) k

end Cluster

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
