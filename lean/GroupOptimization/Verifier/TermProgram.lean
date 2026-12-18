import GroupOptimization.Verifier.Consistency
import GroupOptimization.Verifier.ProjectionRows

/-!
# Constructing sparse terms, prescribed values and violation rows

A symbol carrying a sparse name has a constant tag, followed by two
rational registers. Only explicit list and matrix dimensions serve
as iteration bounds.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Verifier Polyhedra StarRefinement

variable {Ω : Type*} {E : Env Ω} {a b p n : Ω → ℕ} {z : Ω → ℤ} {s : Ω → Bool}
  {t : Ω → Symbol × ℤ} {r : Ω → Form}

theorem intZero (E : Env Ω) : SP E (fun _ ↦ .rat ((0 : ℤ) : ℚ)) :=
  (zeroQ E).congr fun _ ↦ by simp

theorem intOne (E : Env Ω) : SP E (fun _ ↦ .rat ((1 : ℤ) : ℚ)) :=
  (oneQ E).congr fun _ ↦ by simp

theorem signInt (hs : SP E (fun u ↦ .bit (s u))) (hz : SP E (fun u ↦ .rat (z u))) :
    SP E (fun u ↦ .rat ((signed (s u) (z u) : ℤ) : ℚ)) :=
  (hs.holds.iteQ hz.negQ hz).congr fun _ ↦ by simp [signed]

theorem labelSymbol (ha : SP E (fun u ↦ .rat (a u))) :
    SP E (fun u ↦ .symbol (label (a u))) :=
  (zero E).both (ha.both ((zeroQ E).congr fun _ ↦ by simp [label]))

theorem vertexSymbol (hb : SP E (fun u ↦ .rat (b u))) (ha : SP E (fun u ↦ .rat (a u))) :
    SP E (fun u ↦ .symbol (vertex (b u) (a u))) :=
  (one E).both (hb.both ha)

theorem termSymbol {k : Ω → Symbol} (hk : SP E (fun u ↦ .symbol (k u)))
    (hz : SP E (fun u ↦ .rat (z u))) :
    SP E (fun u ↦ .term (k u,z u)) :=
  hk.both hz

theorem oneTerm (ht : SP E (fun u ↦ .term (t u))) : SP E (fun u ↦ .form [t u]) :=
  ht.singleton (e := fun _ ↦ .term) (a := t)

theorem consTerm (ht : SP E (fun u ↦ .term (t u))) (hr : SP E (fun u ↦ .form (r u))) :
    SP E (fun u ↦ .form (t u :: r u)) := ht.oneTerm.append hr

theorem makeRow (hr : SP E (fun u ↦ .form (r u))) (hz : SP E (fun u ↦ .rat (z u))) :
    SP E (fun u ↦ .sparseRow (r u,z u)) :=
  hr.both hz

theorem pinRow (ha : SP E (fun u ↦ .rat (a u))) (hz : SP E (fun u ↦ .rat (z u))) :
    SP E (fun u ↦ .sparseRow (Verifier.pin (a u) (z u))) :=
  (ha.labelSymbol.termSymbol (intOne E)).oneTerm.makeRow hz

theorem liftRows (hp : SP E (fun u ↦ .idx (p u))) (hn : SP E (fun u ↦ .idx (n u)))
    {j : ∀ u, Fin (n u)} (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .rows (free (p u) (unit (n u) (j u)))) := by
  refine toList (e := fun _ ↦ Value.sparseRow) (hn.vec fun D l hi ↦ ?_)
  have hv := (hi.eqFin (hj.pull l)).iteQ (oneQ D) (zeroQ D)
  exact ((hp.pull l).add hi).castQ.pinRow (hv.congr fun _ ↦ by simp [unit])

variable {A : ∀ u, Mat ℤ (p u) (n u)}

theorem violationRow (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .mat ((A u).map Int.cast))) {i : ∀ u, Fin (p u)}
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .sparseRow (violation (A u) (i u))) := by
  have hb := hi.castQ.labelSymbol.termSymbol (intOne E)
  refine (hb.consTerm ?_).makeRow (intOne E)
  refine toList (e := fun _ ↦ Value.term) (hn.vec fun D l hj ↦ ?_)
  exact ((ha.len.pull l).add hj).castQ.labelSymbol.termSymbol (((ha.line hi).pull l).entry hj)

theorem consRow {a : Ω → Row} {xs : Ω → Rows}
    (ha : SP E (fun u ↦ .sparseRow (a u))) (hx : SP E (fun u ↦ .rows (xs u))) :
    SP E (fun u ↦ .rows (a u :: xs u)) :=
  (ha.singleton (e := fun _ ↦ .sparseRow) (a := a)).append hx

end GroupOptimization.GroupSFM.Machine.Run
