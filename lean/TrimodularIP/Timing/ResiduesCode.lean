import TrimodularIP.Timing.Target

/-!
Charged remainder operations and deterministic pivot choice for Step 1.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Basis

open Matrix Finset Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine PrimeBasis

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {p : Ω → ℤ}
    {B R : ∀ u, Mat ℤ (n u) (n u)}

theorem residuesCode (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ .mat (overQ (B u)))) (hn : ∀ u, (B u).det ≠ 0)
    (hp : SP E (fun u ↦ .rat (p u))) (hpos : ∀ u, 0 < p u) :
    ISP E (fun u ↦ .mat (overQ (residues (B u) (p u)))) := by
  have hadj := ha.adjugateZ hn
  refine (ha.len.integer hs).vec fun D l hi ↦ ?_
  refine ((ha.len.pull l).integer (l.silent hs)).vec fun F t hj ↦ ?_
  have x : SP F (fun i ↦ .rat ((B i.1.1).adjugate i.1.2 i.2)) :=
    (((hadj.pull l).line hi).pull t).entry hj
  have ht := (t.trans l).silent hs
  have hd := ((x.both (hp.pull (t.trans l))).integer ht).divMod (fun _ ↦ hpos _)
  exact hd.share ht fun _ w z ↦ z.snd.integer (w.silent ht)

/-- Fixing the scan order makes the subroutine independent of any witnesses. -/
theorem pivotCode (hr : SP E (fun u ↦ .mat (overQ (R u))))
    (h : ∀ u, ∃ a i, R u a i ≠ 0) :
    SP E (fun u ↦ .idx (pivotRow (h u)).val) ∧
    SP E (fun u ↦ .idx (pivotCol (h u)).val) := by
  let : ∀ u, DecidablePred (fun a ↦ ∃ i, R u a i ≠ 0) :=
    fun u a ↦ Nat.decidableExistsFin (fun i ↦ R u a i ≠ 0)
  have ha := hr.len.selectIndex (R := fun u a ↦ ∃ i, R u a i ≠ 0) h fun _ l hi ↦
    (hr.len.pull l).any (R := fun a i ↦ R a.1 a.2 i ≠ 0) fun F t hj ↦
      (((((hr.pull l).line hi).pull t).entry hj).eqZ (Run.literalInt F 0)).neg
  have hi := hr.len.selectIndex (R := fun u i ↦ R u (pick (h u)) i ≠ 0)
    (fun u ↦ pick_spec (h u)) fun F l hj ↦
      ((((hr.line ha).pull l).entry hj).eqZ (Run.literalInt F 0)).neg
  exact ⟨ha,hi⟩

theorem rowCode {a i : ∀ u, Fin (n u)}
    (hr : SP E (fun u ↦ .mat (overQ (R u)))) (hp : SP E (fun u ↦ .rat (p u)))
    (ha : SP E (fun u ↦ .idx (a u).val)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .integerVector (row (R u) (p u) (a u) (i u))) := by
  have h := hr.line ha
  have ht := (h.entry hi).eqZ (Run.literalInt E 1)
  refine hr.len.vector fun D l hj ↦ ?_
  have hx := (h.pull l).entry hj
  have hz := hx.eqZ (Run.literalInt D 0)
  refine ((ht.pull l).iteQ hx (hz.iteQ (.zeroQ D) ((hp.pull l).subQ hx))).congr fun j ↦ ?_
  simp [row,orient,overQ]

end GroupOptimization.TrimodularIP.Short.Basis
