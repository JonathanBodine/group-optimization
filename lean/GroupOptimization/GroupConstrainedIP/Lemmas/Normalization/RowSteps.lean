import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowBase

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset MinorBounds OrderedRow IP GroupSFM GroupSFM.Machine
open Circuits (columns realMat μ)
open scoped Classical
variable {p n k r D : ℕ} {T : Mat ℤ p n} {w v : Fin k → OrderedRow n} {U : Submodule ℝ (Vec ℝ n)}

variable {Ω : Type*} {E : Env Ω} {P N : Ω → ℕ} {A : ∀ u, Mat ℤ (P u) (N u)}
    {b : ∀ u, Vec ℤ (P u)} {W : ∀ u, Fin k → OrderedRow (N u)}
    {i : Ω → Fin k}

def entry (b : Vec ℤ p) (h : Retained T w D) (i : Fin k) : Value :=
  .pair (.bit (decide (denom h i ∣ numer b h i))) (result b h i).input

theorem oneRow (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hr : ∀ u, Retained (A u) (W u) D) (hi : SP E (fun u ↦ .idx (i u).val)) :
    ISP E (fun u ↦ entry (b u) (hr u) (i u)) := by
  let x := fun u ↦ raw (frameAt (A u) (W u) (i u)) (pivot (hr u) (i u)) (W u (i u)).w
  have h := compute ha hr hi
  refine (ISP.rowDivisor hs h.fst D).share hs fun U l hd ↦ ?_
  have ht : SP U (fun u ↦ .rat (↑(divisor D (x u)) : ℤ)) :=
    hd.congr fun _ ↦ by simp [x]
  have den : SP U (fun u ↦ .rat (denom (hr u) (i u))) :=
    (((Certificates.factors (denominators ha)).pull l).mulQ ht).congr fun _ ↦ by simp [denom,x]
  have hn := h.snd.pull l
  have ok := ISP.dividesZ (l.silent hs) den hn
  have hx : ISP U (fun u ↦ .heights (divided D (x u))) := by
    refine ((h.fst.len.pull l).integer (l.silent hs)).vec fun _ r hj ↦ ?_
    exact ISP.quotientZ ((r.trans l).silent hs) ((h.fst.pull (r.trans l)).entry hj) (ht.pull r)
  have one : SP U (fun _ ↦ .rat (↑(1 : ℕ))) := (Run.oneQ U).congr fun _ ↦ by simp
  exact ok.pair (hx.pair ((ISP.quotientZ (l.silent hs) hn den).pair (one.integer (l.silent hs))))

theorem program (hs : ∀ u, E.oracle u = silent)
    (ha : SP E (fun u ↦ data (A u) (b u) (W u)))
    (hr : ∀ u, Retained (A u) (W u) D) :
    ISP E (fun u ↦ answer (b u) (hr u)) := by
  have tab : ISP E (fun u ↦ .vec k (entry (b u) (hr u))) := by
    refine (ha.snd.snd.len.integer hs).vec fun _ l hi ↦ ?_
    exact oneRow (E := _) (Ω := Steps (fun _ : Ω ↦ k)) (D := D) (k := k) (A := fun j ↦ A j.1) (b := fun j ↦ b j.1)
      (W := fun j ↦ W j.1) (i := fun i ↦ i.2) (l.silent hs) (ha.pull l) (fun i ↦ hr i.1) hi
  refine tab.share hs fun U l ht ↦ ?_
  have ok : SP U (fun u ↦ .bit (decide (integral (b u) (hr u)))) := by
    refine (ht.len.all (R := fun u i ↦ denom (hr u) i ∣ numer (b u) (hr u) i) ?_)
    exact fun _ r hi ↦ ((ht.pull r).get (i := fun j ↦ j.2) hi).fst
  have rows : SP U (fun u ↦ .vec k fun i ↦ (result (b u) (hr u) i).input) :=
    ht.len.vec fun _ r hi ↦ ((ht.pull r).get (i := fun j ↦ j.2) hi).snd
  exact (ok.ite ((Run.yes U).both rows) ((Run.no U).both (Run.no U))).integer (l.silent hs)

end GroupOptimization.GroupConstrainedIP.RowBound
