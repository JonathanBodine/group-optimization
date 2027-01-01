import GeneralDeltaIP.AstraHost.First

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Bit program for Lemma F.3 -/

namespace Code

open findingSeparation_aux_search

variable {Ω : Type*} {E : Env Ω} {n d m v : Ω → ℕ}

theorem succ (h : SP E (fun u ↦ .idx (m u))) :
    SP E (fun u ↦ numbers (@Fin.succ (m u))) :=
  h.vec fun F _ i ↦ i.add (Run.const F 1)

theorem edges (h : SP E (fun u ↦ .idx (m u))) :
    SP E (fun u ↦ .mat (overQ (allEdges (m u)))) := by
  have M := h.add (Run.const E 1)
  refine h.vec fun D l i ↦ ((M.mul M).pull l).vector fun F v j ↦ ?_
  have hi := (i.pull v).add (Run.const F 1)
  have c := M.pull (v.trans l)
  have a := c.unpackRow c j
  have b := c.unpackVertex c j
  have e := Run.literalInt F 1
  have z := Run.literalInt F 0
  have x := ((hi.eq a).ite e z).congr fun _ ↦ (apply_ite Value.rat _ _ _).symm
  have y := ((hi.eq b).ite e z).congr fun _ ↦ (apply_ite Value.rat _ _ _).symm
  refine (x.subQ y).congr fun u ↦ ?_
  simp [overQ,allEdges,edge,Pi.single_apply,Fin.ext_iff]

theorem marks {A : ∀ u, Mat ℤ (d u) (n u)} (h : SP E (fun u ↦ .mat (overQ (A u))))
    (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .vec (n u) fun j ↦ tab (oneMark ((A u).col j))) := by
  refine hn.vec fun _ l j ↦ (h.len.pull l).vec fun F v i ↦ Run.fixedVector fun z ↦ ?_
  fin_cases z
  · exact ((h.pull (v.trans l)).line i).entry (j.pull v)
  · exact Run.literalInt F 0
  exact Run.literalInt F 0

variable {B : ∀ u, Block (v u) (m u+1)}

theorem start (h : SP E (fun u ↦ (B u).code)) (large : ∀ u, 3 ≤ m u) :
    SP E (fun u ↦ ((B u).start (large u)).code) := by
  have hn := h.fst
  have hm : SP E (fun u ↦ .idx (m u)) := h.snd.fst.sub (Run.const E 1)
  have M : SP E (fun u ↦ .mat (overQ (B u).M)) := h.snd.snd.fst
  have P : SP E (fun u ↦ .mat (overQ (B u).P)) := h.snd.snd.snd.fst
  have D : SP E (fun u ↦ .mat (overQ (B u).D)) := h.snd.snd.snd.snd
  have hi := M.representingSeparation_aux_shoreChart hn.empty
  have norm : SP E (fun u ↦ .mat (overQ (B u).norm)) := Resign.chartProgram M hn hi
    (fun u ↦ (B u).tu) (fun u ↦ (B u).F.basis)
  have clear : SP E (fun u ↦ .mat (overQ (B u).cleared)) :=
    minus P ((P.representingSeparation_aux_columnsZ hi).representingSeparation_aux_matrixMulZ norm hn) hn
  have tr : SP E (fun u ↦ .mat (overQ (B u).Dᵀ)) := D.transposed h.snd.fst
  have read := tr.representingSeparation_aux_matrixMulZ clear hn
  have old : SP E (fun u ↦ .mat (overQ (B u).old)) :=
    rows norm (read.representingSeparation_aux_rowsZ (succ hm))
  have w : SP E (fun u ↦ .mat (overQ (B u).W)) := rows (zeroMatrix norm.len h.snd.fst)
    (h.snd.fst.representingSeparation_aux_identityZ.representingSeparation_aux_rowsZ (succ hm))
  have count := h.snd.fst.mul h.snd.fst
  have extra := rows (zeroMatrix norm.len count) (edges hm)
  have c := clean (cols old extra) (hn.add count)
  have pivot : SP E (fun u ↦ numbers (Fin.elim0 : Fin 0 → Fin (B u).n)) :=
    (Run.const E 0).vec fun _ _ _ ↦ by
      exact (Run.const _ 0).congr fun u ↦ u.2.elim0
  have own : SP E (fun u ↦ numbers (id : Fin (B u).n → Fin (B u).n)) :=
    hn.vec fun _ _ i ↦ i
  exact (c.fst.both (c.snd.both w)).both ((zeroMatrix (Run.const E 0) hn).both
    (old.both (pivot.both (own.both (marks old hn)))))

end Code

theorem first : First := by
  have a : Binary Initial.src Initial.src := Act.arg _ rfl
  have b : Binary Initial.src (fun i ↦ (i.B.start i.large).code) :=
    Binary.map a.fst a.snd fun _ h ↦ Code.start (B := Initial.B) h Initial.large
  apply bitRun_iff.mpr
  refine Procedure.iff_binary.mpr ⟨_,b,fun i ↦ ?_⟩
  have valid := i.B.start_valid i.large
  exact ⟨_,rfl,valid,valid.ternary,rfl,i.B.count,i.B.first_rel i.large,i.B.unique,rfl⟩

end GroupOptimization.GeneralDeltaIP.Astra.Host
