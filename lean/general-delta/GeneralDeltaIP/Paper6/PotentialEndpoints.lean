import GeneralDeltaIP.Paper6.PotentialCorners
import GeneralDeltaIP.Paper6.PotentialInterval

/-! # Computing mesh endpoints and boundary shifts from the common planar data -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Planar Graphic.Grid

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}

theorem pairParts {v : ∀ i, Fin (m i * n i)} (a : SP E (fun i ↦ .idx (m i)))
    (b : SP E (fun i ↦ .idx (n i))) (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .idx (finProdFinEquiv.symm (v i)).1.val) ∧
    SP E (fun i ↦ .idx (finProdFinEquiv.symm (v i)).2.val) := by
  let z := fun i ↦ finProdFinEquiv.symm (v i)
  have k : SP E (fun i ↦ .idx (Graphic.Grid.pack (z i).1 (z i).2).val) := by
    refine key.congr fun i ↦ ?_
    change Value.idx (v i).val = Value.idx (finProdFinEquiv (z i)).val
    simp only [z,Equiv.apply_symm_apply]
  exact ⟨(a.gridRow b k).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (m i)).val)
      (Graphic.Grid.row_pack (z i).1 (z i).2),
    (b.unpackVertex a k).congr fun i ↦ congrArg (fun j ↦ Value.idx (j : Fin (n i)).val)
      (Graphic.Grid.col_pack (z i).1 (z i).2)⟩

variable {D : Ω → Data} {u : ∀ i, Fin (D i).a}

theorem cellCode (arg : SP E (fun i ↦ (D i).encode)) (r : SP E (fun i ↦ .idx (m i)))
    (a : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx (ordinal (D i) ((D i).cell (m i) (n i)))) := by
  have pos := (r.lt arg.fst).conj (a.lt arg.snd.fst)
  refine (pos.iteIdx (((r.mul arg.snd.fst).add a).add (.one E)) (Run.const E 0)).congr fun i ↦ ?_
  rw [Data.cell]
  split_ifs with p
  · change Value.idx (m i * (D i).m + n i + 1) =
      Value.idx (n i + (D i).m * m i + 1)
    rw [mul_comm,add_comm ((D i).m * m i)]
  rfl

theorem cornersCode (arg : SP E (fun i ↦ (D i).encode)) (j : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .idx (ordinal (D i) ((D i).start (u i)))) ∧
    SP E (fun i ↦ .idx (ordinal (D i) ((D i).stop (u i)))) := by
  have three := Run.const E 3
  obtain ⟨x,y⟩ := pairParts arg.fst (arg.snd.fst.mul three) j
  obtain ⟨a,b⟩ := pairParts arg.snd.fst three y
  let e := fun i ↦ (D i).index.symm (u i)
  have r : SP E (fun i ↦ .idx (e i).1.val) := x
  have v : SP E (fun i ↦ .idx (e i).2.1.val) := a
  have w : SP E (fun i ↦ .idx (e i).2.2.val) := b
  refine ⟨?_,?_⟩
  · exact ((arg.snd.fst.packIndex r v).add (.one E))
  have t0 := cellCode arg (r.add (.one E)) v
  have t1 := cellCode arg r (v.add (.one E))
  have t2 := cellCode arg (r.add (.one E)) (v.add (.one E))
  refine ((w.eq (.const E 0)).ite t0 ((w.eq (.one E)).ite t1 t2)).congr fun i ↦ ?_
  simp only [Data.stop,← show e i = (D i).index.symm (u i) from rfl]
  generalize (e i).2.2 = a
  fin_cases a <;> rfl

theorem anchorCode (arg : SP E (fun i ↦ (D i).encode)) (k : Fin 3) :
    SP E (fun i ↦ .idx (ordinal (D i) ((D i).anchor k))) := by
  have d (i : Fin 3) := arg.snd.snd.fst.get (i := fun _ ↦ i) (Run.const E i.val)
  have cut : SP E (fun i ↦ .idx ((D i).cut k)) := by
    fin_cases k
    · exact Run.const E 0
    · exact d 0
    exact (d 0).add (d 1)
  exact cellCode arg (arg.fst.sub cut) (cut.sub arg.fst)

theorem shiftCode (arg : SP E (fun i ↦ (D i).encode)) (k : Fin 3) :
    SP E (fun i ↦ .rat ((D i).shift k)) := by
  have b (i : Fin 3) := arg.snd.snd.snd.snd.snd.snd.snd.fst.get
    (i := fun _ ↦ i) (Run.const E i.val)
  fin_cases k
  · exact zeroZ E
  · exact b 0
  exact ((b 0).addQ (b 1)).congr fun _ ↦ by simp [Data.shift,Data.body]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
