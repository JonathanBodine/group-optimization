import GeneralDeltaIP.Paper6.PotentialSource
import GeneralDeltaIP.Paper6.PotentialEndpoints
import GeneralDeltaIP.Paper6.PotentialTags

/-! # Constructing all private rows in a uniform strong program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Planar

namespace Component

def drawing (J : Component) (D : J.Plans) := Value.vec J.s fun i ↦ (D i).encode

variable {Ω : Type} {E : Env Ω} {J : Ω → Component} {D : ∀ i, (J i).Plans}
  {j : ∀ i, Fin (J i).s}

theorem drawingCode {B : ∀ i, (J i).PlansFor} (arg : SP E (fun i ↦ (J i).data)) :
    SP E (fun i ↦ (J i).drawing ((J i).networks (B i))) := by
  refine arg.snd.snd.fst.len.vec fun F l k ↦ ?_
  exact Rows.networkCode (E := F) (T := fun i ↦ (J i.1).T i.2) (B := fun i ↦ B i.1 i.2)
    ((arg.snd.snd.fst.pull l).get (i := fun i ↦ i.2) k)

theorem slotsCode (h : SP E (fun i ↦ (J i).drawing (D i))) :
    SP E (fun i ↦ .idx ((J i).slots (D i))) := by
  refine h.len.sumIdx fun F l k ↦ ?_
  have d := (h.pull l).get (i := fun i ↦ i.2) k
  exact (d.fst.mul d.snd.fst).add (.one F)

theorem sizeCode (arg : SP E (fun i ↦ (J i).data)) (h : SP E (fun i ↦ (J i).drawing (D i))) :
    SP E (fun i ↦ .idx ((J i).N (D i))) :=
  arg.snd.fst.len.add (h.len.mul (slotsCode h))

theorem limitCode (arg : SP E (fun i ↦ (J i).data)) (h : SP E (fun i ↦ (J i).drawing (D i))) :
    SP E (fun i ↦ .rat ((J i).limit (D i))) := by
  have num := h.len.sumIdx (x := fun i j ↦ (D i j).p)
    fun _ l k ↦ ((h.pull l).get (i := fun i ↦ i.2) k).fst
  exact (arg.fst.fst.addQ num.castQ).congr fun _ ↦ by simp [limit]

theorem vertexCode {x : ∀ i, (D i (j i)).Face}
    (arg : SP E (fun i ↦ (J i).data)) (h : SP E (fun i ↦ (J i).drawing (D i)))
    (k : SP E (fun i ↦ .idx (j i).val)) (f : SP E (fun i ↦ .idx (ordinal (D i (j i)) (x i)))) :
    SP E (fun i ↦ .idx ((J i).vertex (D i) (j i) (x i)).val) := by
  have key := (slotsCode h).packIndex k f (v := fun i ↦ (J i).addr (D i) (j i) (x i))
  exact arg.snd.fst.len.add key

theorem terminalCode (arg : SP E (fun i ↦ (J i).data))
    (k : SP E (fun i ↦ .idx (j i).val)) (a : Fin 3) :
    SP E (fun i ↦ site ((J i).terminal (D i) (j i) a)) := by
  have u := (arg.snd.snd.snd.get k).get (i := fun _ ↦ a) (Run.const E a.val)
  refine u.congr fun i ↦ ?_
  rw [terminal]
  cases (J i).p (j i) a <;> rfl

theorem meshCode {u : ∀ i, Fin (D i (j i)).a}
    (arg : SP E (fun i ↦ (J i).data)) (h : SP E (fun i ↦ (J i).drawing (D i)))
    (k : SP E (fun i ↦ .idx (j i).val)) (a : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ ((J i).mesh (D i) (j i) (u i)).input) := by
  have d := h.get k
  obtain ⟨l,r⟩ := cornersCode d a
  have left := vertexCode arg h k l
  have right := vertexCode arg h k r
  have price := d.snd.snd.snd.snd.snd.snd.fst.entry a
  have head := (right.add (.one E)).both (bitConst E true)
  have one : SP E (fun _ ↦ .rat (1:ℤ)) := (Run.one E).castQ.congr fun _ ↦ by simp
  exact left.both (head.both ((zeroZ E).both (one.both price)))

theorem portCode (arg : SP E (fun i ↦ (J i).data)) (h : SP E (fun i ↦ (J i).drawing (D i)))
    (k : SP E (fun i ↦ .idx (j i).val)) (a : Fin 3) :
    SP E (fun i ↦ ((J i).port (D i) (j i) a).input) := by
  have cost := shiftCode (h.get k) a
  have src := vertexCode arg h k (anchorCode (h.get k) a)
  exact src.both ((terminalCode (D := D) arg k a).both (cost.both (cost.both (zeroZ E))))

theorem extensionCode (arg : SP E (fun i ↦ (J i).data)) (h : SP E (fun i ↦ (J i).drawing (D i)))
    (k : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ ((J i).extension (D i) (j i)).input) := by
  have size := sizeCode arg h
  have cap := limitCode arg h
  have d := h.get k
  have count : SP E (fun i ↦ .idx (D i (j i)).a) := d.fst.mul (d.snd.fst.mul (.const E 3))
  refine Panel.mergeCode (Panel.batchCode size cap ?_) (Panel.batchCode size cap ?_)
  · refine count.vec fun F l i ↦ Tube.rowCode (size.pull l) (cap.pull l) ?_
    exact meshCode (arg.pull l) (h.pull l) (k.pull l) i
  exact Run.fixedVector fun a ↦ Tube.rowCode size cap (portCode arg h k a)

theorem panelCode (arg : SP E (fun i ↦ (J i).data)) (h : SP E (fun i ↦ (J i).drawing (D i))) :
    SP E (fun i ↦ ((J i).panel (D i)).input) := by
  have size := sizeCode arg h
  have cap := limitCode arg h
  refine Panel.mergeCode (publicCode arg cap size) (Panel.batchCode size cap ?_)
  exact h.len.vec fun _ l j ↦ extensionCode (arg.pull l) (h.pull l) j

theorem budgetCode (arg : SP E (fun i ↦ (J i).data)) : SP E (fun i ↦ .idx (J i).budget) := by
  refine arg.snd.snd.fst.len.sumIdx fun F l k ↦ ?_
  exact (Run.const F 3).mul ((arg.snd.snd.fst.pull l).get (i := fun i ↦ i.2) k).len

end Component

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
