import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassInverse
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassScan

noncomputable section

/-!
# Comparing representatives in the lattice quotient

Compute the candidate inverse image by division with a positive
denominator. Test the original equation as well as its group label.
This handles arbitrary representatives, including ones whose difference
does not lie in the image of the integer matrix.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Polyhedra IP IP.Lattice Matrix LP

variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ}
  {L : ∀ u, Labelling.{0} (n u)} {x y : ∀ u, Vec ℤ (n u)}
  {A : ∀ u, Mat ℤ (p u) (n u)} {B : ∀ u, Mat ℤ (n u) (n u)}
  {D : ∀ u, Inverse (B u)}

theorem subHeights (hx : SP E (fun u ↦ .heights (x u)))
    (hy : SP E (fun u ↦ .heights (y u))) :
    SP E (fun u ↦ .heights (x u - y u)) :=
  (hx.addHeights (GroupConstrainedIP.Certificates.negProgram hy)).congr fun _ ↦ by rw [sub_eq_add_neg]

theorem latticeSolve (hd : SP E (fun u ↦ .inverseZ (D u)))
    (hx : SP E (fun u ↦ .heights (x u))) (hs : ∀ u, E.oracle u = silent) :
    ISP E (fun u ↦ .heights ((D u).solve (x u))) := by
  have hb : SP E (fun u ↦ .heights fun _ : Fin (n u) ↦ ((D u).den : ℤ)) := by
    refine hx.len.vector fun _ l _ ↦ ?_
    exact (hd.fst.pull l).congr fun _ ↦ by simp
  have hp := (hd.snd.matrixVecZ hx).divArrayPass hb hs fun u _ ↦ by exact_mod_cast (D u).pos
  exact hp.share hs fun _ l ht ↦ ht.fst.integer (l.silent hs)

theorem latticeComparison (h : SP E (fun u ↦ (L u).input))
    (hb : SP E (fun u ↦ .integerMatrix (B u)))
    (hd : SP E (fun u ↦ .inverseZ (D u))) (hs : ∀ u, E.oracle u = silent) :
    Comparison E (A := fun u ↦ Vec ℤ (n u)) (fun _ ↦ Value.heights)
      (fun u ↦ (D u).same (L u).γ) := by
  intro _ F _ l a b ha hc
  have hz := ha.subHeights hc
  have hx := (hd.pull l).latticeSolve hz (l.silent hs)
  refine hx.share (l.silent hs) fun U r hv ↦ ?_
  have he := ((hb.pull (r.trans l)).matrixVecZ hv).heightsEq (hz.pull r)
  have hg := (h.pull (r.trans l)).boundedLabel hv ((r.trans l).silent hs)
  refine hg.share ((r.trans l).silent hs) fun _ t hf ↦ ?_
  have ht := t.trans (r.trans l)
  exact ((he.pull t).conj (hf.elementEq (h.labellingGroup.fst.pull ht))).integer (ht.silent hs)

theorem latticeRepresentatives (h : SP E (fun u ↦ (L u).input))
    (hb : SP E (fun u ↦ .integerMatrix (B u)))
    (hd : SP E (fun u ↦ .inverseZ (D u))) (hs : ∀ u, E.oracle u = silent)
    (hd' : SP E (fun u ↦ .idx (D u).den)) :
    ISP E (fun u ↦ .list Value.heights ((D u).representatives (L u).γ)) := by
  refine Comparison.representatives (h.latticeComparison hb hd hs) hs
    hb.len ((hd'.mul h.inputOrder).sub (.one E)) ?_
  intro u j
  have := Lattice.finite (B u) (L u).γ (D u).det_ne
  refine (Search.reps_length _ _ ((D u).test (L u).γ) j).trans ?_
  have hd := Lattice.card_le (B u) (L u).γ (D u).det_ne
  rw [(D u).den_eq, ← Nat.card_eq_fintype_card]
  omega

end GroupOptimization.GroupSFM.Machine.Run

namespace GroupOptimization

open Polyhedra IP IP.Lattice GroupSFM Matrix

namespace GroupSFM.Machine

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}

/-- Retrieve an index from a charged program testing for that index.
The witness i appears only in the specification. -/
theorem ISP.locate {i : ∀ u, Fin (n u)} (hs : ∀ u, E.oracle u = silent)
    (hn : SP E (fun u ↦ .idx (n u)))
    (step : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun j ↦ .idx j.2.val) →
      ISP D (fun j ↦ .bit (decide (j.2 = i j.1)))) :
    ISP E (fun u ↦ .idx (i u).val) := by
  have hp := (hn.integer hs).vec (x := fun u j ↦ .bit (decide (j = i u))) step
  refine hp.share hs fun F l hv ↦ ?_
  have hi := hv.len.sumIdx (x := fun u j ↦ if j = i u then j.val else 0) fun D r hj ↦
    ((hv.pull r).get hj).iteIdx hj (Run.zero D)
  exact (hi.integer (l.silent hs)).congr fun _ ↦ by simp

namespace Run

variable {L : ∀ u, Labelling.{0} (n u)} {x : ∀ u, Vec ℤ (n u)}
  {B : ∀ u, Mat ℤ (n u) (n u)} {D : ∀ u, Inverse (B u)}

/-- A charged lookup of the class of an integer vector. -/
theorem latticeElement (h : SP E (fun u ↦ (L u).input))
    (hb : SP E (fun u ↦ .integerMatrix (B u)))
    (hd : SP E (fun u ↦ .inverseZ (D u))) (hs : ∀ u, E.oracle u = silent)
    (hr : SP E (fun u ↦ .list Value.heights ((D u).representatives (L u).γ)))
    (hx : SP E (fun u ↦ .heights (x u))) :
    ISP E (fun u ↦ .element ((D u).numbering (L u).γ) ((D u).encode (L u).γ (x u))) := by
  refine ISP.locate hs hr.len fun F l hi ↦ ?_
  have hc := h.latticeComparison hb hd hs l _ _ (hx.pull l)
    ((hr.pull l).listGet (i := fun i ↦ i.2) hi)
  exact hc.congr fun i ↦ by
    apply congrArg Value.bit
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Inverse.number_match]

end Run
end GroupSFM.Machine
end GroupOptimization

namespace GroupOptimization

open Polyhedra IP IP.Lattice GroupSFM Matrix

namespace GroupSFM.Machine

def Value.latticeData {n : ℕ} {B : Mat ℤ n n} (D : Inverse B) (L : Labelling.{0} n) :=
  pair (.bit (D.target L.γ L.r).isSome) (D.labelling L.γ ((D.target L.γ L.r).getD 0)).input

namespace Run

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
  {L : ∀ u, Labelling.{0} (n u)} {B : ∀ u, Mat ℤ (n u) (n u)}
  {D : ∀ u, Inverse (B u)} {x : ∀ u, Vec ℤ (n u)}

variable (h : SP E (fun u ↦ (L u).input)) (hb : SP E (fun u ↦ .integerMatrix (B u)))
  (hd : SP E (fun u ↦ .inverseZ (D u))) (hs : ∀ u, E.oracle u = silent)
  (hr : SP E (fun u ↦ .list Value.heights ((D u).representatives (L u).γ)))

include h hb hd hs hr

theorem latticeTable :
    ISP E (fun u ↦ .fixedTable ((D u).numbering (L u).γ)) := by
  refine (hr.len.integer hs).vec fun F l hi ↦ ?_
  have ha := (hr.pull l).listGet (i := fun i ↦ i.2) hi
  refine ((hr.len.pull l).integer (l.silent hs)).vec fun U r hj ↦ ?_
  have ht := r.trans l
  have hc := (hr.pull ht).listGet (i := fun j ↦ j.2) hj
  exact (h.pull ht).latticeElement (hb.pull ht) (hd.pull ht) (ht.silent hs)
    (hr.pull ht) ((ha.pull r).addHeights hc)

theorem latticeCoordinates :
    ISP E (fun u ↦ .labels ((D u).numbering (L u).γ) ((D u).labels (L u).γ)) := by
  refine (hb.len.integer hs).vec fun F l hi ↦ ?_
  exact (h.pull l).latticeElement (hb.pull l) (hd.pull l) (l.silent hs)
    (hr.pull l) ((hb.len.pull l).singleHeight hi)

/-- Construct the new labelling with the class of any specified vector
as target. -/
theorem latticeLabelling (hx : SP E (fun u ↦ .heights (x u))) :
    ISP E (fun u ↦ ((D u).labelling (L u).γ ((D u).encode (L u).γ (x u))).input) :=
  (h.latticeTable hb hd hs hr).pair
    ((h.latticeCoordinates hb hd hs hr).pair (h.latticeElement hb hd hs hr hx))

omit hr in
theorem latticeData (hd' : SP E (fun u ↦ .idx (D u).den)) :
    ISP E (fun u ↦ .latticeData (D u) (L u)) := by
  have hp := (h.labelPreimage hs).pair (h.latticeRepresentatives hb hd hs hd')
  refine hp.share hs fun F l hv ↦ ?_
  have hx := (hb.pull l).matrixVecZ hv.fst.snd
  have ht := (h.pull l).latticeLabelling (hb.pull l) (hd.pull l) (l.silent hs) hv.snd hx
  refine ((hv.fst.fst.integer (l.silent hs)).pair ht).congr fun u ↦ ?_
  rw [Value.latticeData, Inverse.target_default, Inverse.target, Option.isSome_map]
  rfl

end Run
end GroupSFM.Machine
end GroupOptimization
