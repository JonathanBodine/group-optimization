import GroupOptimization.Verifier.DisplayCases
import GroupOptimization.Verifier.TermProgram

/-!
# Charging the sparse display equations
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open StarRefinement Polyhedra Verifier

variable {Ω : Type*} {E : Env Ω} {b v e : Ω → ℕ}
  {a : ∀ u, Fin (e u) → ℕ} {s : ∀ u, Fin (e u) → Bool} {c : ∀ u, Vec ℤ (e u)}
  {G : ∀ u, Graph (v u) (e u)}

theorem weightedRow (ha : SP E (fun u ↦ .slotIDs (a u)))
    (hs : SP E (fun u ↦ .vec (e u) fun i ↦ .bit (s u i)))
    (hc : SP E (fun u ↦ .rats fun i ↦ (c u i : ℚ))) :
    SP E (fun u ↦ .sparseRow (weighted (a u) (s u) (c u))) := by
  refine makeRow ?_ (intZero E)
  refine toList (e := fun _ ↦ Value.term) (ha.len.vec fun _ l hi ↦ ?_)
  exact ((ha.pull l).entry hi).labelSymbol.termSymbol
    (((hs.pull l).get hi).signInt ((hc.pull l).entry hi))

theorem incidenceRow (hg : SP E (fun u ↦ .signedGraph (G u))) {k : ∀ u, Fin (v u)}
    (hk : SP E (fun u ↦ .rat (k u).val)) :
    SP E (fun u ↦ .rats fun i ↦ ((G u).incidence (k u) i : ℚ)) := by
  have ht := hg.snd.fst
  have hh := hg.snd.snd
  refine ht.len.vector fun D l hi ↦ ?_
  have h := (((hh.pull l).entry hi).eqQ (hk.pull l)).iteQ (oneQ D) (zeroQ D)
  have g := (((ht.pull l).entry hi).eqQ (hk.pull l)).iteQ (oneQ D) (zeroQ D)
  exact (h.subQ g).congr fun _ ↦ by simp [Digraph.incidence, Fin.ext_iff]

theorem cutEquation (hb : SP E (fun u ↦ .rat (b u))) (ha : SP E (fun u ↦ .slotIDs (a u)))
    (hs : SP E (fun u ↦ .vec (e u) fun i ↦ .bit (s u i)))
    (hg : SP E (fun u ↦ .signedGraph (G u))) {i : ∀ u, Fin (e u)}
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .sparseRow (cutRow (b u) (a u) (s u) (G u) (i u))) := by
  have h₁ := (ha.entry hi).labelSymbol.termSymbol ((hs.get hi).signInt (intOne E))
  have h₂ := (hb.vertexSymbol (hg.snd.fst.entry hi)).termSymbol (intOne E)
  have hz : SP E (fun _ ↦ .rat ((-1 : ℤ) : ℚ)) := (oneQ E).negQ.congr fun _ ↦ by simp
  have h₃ := (hb.vertexSymbol (hg.snd.snd.entry hi)).termSymbol hz
  exact (h₁.consTerm (h₂.consTerm h₃.oneTerm)).makeRow (intZero E)

theorem localRows {d : ∀ u, Display (e u)}
    (hb : SP E (fun u ↦ .rat (b u))) (ha : SP E (fun u ↦ .slotIDs (a u)))
    (hs : SP E (fun u ↦ .vec (e u) fun i ↦ .bit (s u i)))
    (hd : SP E (fun u ↦ .signedDisplay (d u))) :
    SP E (fun u ↦ .rows (displayRows (b u) (a u) (s u) (d u))) := by
  refine hd.byDisplay (fun u r ↦ .rows (displayRows (b u) (a u) (s u) r)) ?_ ?_ ?_
  · intro U j v D l H h
    simp only [displayRows]
    refine append (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
    · refine toList (e := fun _ ↦ Value.sparseRow) ((ha.len.pull l).vec fun F k hi ↦ ?_)
      exact (ha.pull (k.trans l)).weightedRow (hs.pull (k.trans l))
        ((h.pull k).incidenceRow ((h.snd.fst.pull k).entry hi))
    refine toList (e := fun _ ↦ Value.sparseRow) ((ha.len.pull l).vec fun F k hi ↦ ?_)
    exact (ha.pull (k.trans l)).weightedRow (hs.pull (k.trans l))
      ((h.pull k).incidenceRow ((h.snd.snd.pull k).entry hi))
  · intro U j v D l H h
    refine toList (e := fun _ ↦ Value.sparseRow) ((ha.len.pull l).vec fun F k hi ↦ ?_)
    exact (hb.pull (k.trans l)).cutEquation (ha.pull (k.trans l))
      (hs.pull (k.trans l)) (h.pull k) hi
  intro U j r D l A h
  refine toList (e := fun _ ↦ Value.sparseRow) (h.len.vec fun F k hi ↦ ?_)
  exact (ha.pull (k.trans l)).weightedRow (hs.pull (k.trans l)) ((h.pull k).line hi)

theorem signedRows {B : Ω → Bag} (hb : SP E (fun u ↦ .signedBag (B u))) :
    SP E (fun u ↦ .rows (bagRows (B u))) :=
  hb.fst.fst.localRows hb.snd.fst.fst hb.snd.fst.snd hb.snd.snd

theorem allTreeRows {T : Ω → SumTree} (ht : SP E (fun u ↦ .signedTree (T u))) :
    SP E (fun u ↦ .rows (treeRows (T u))) :=
  ht.fst.flatList (α := fun _ ↦ Row) (enc := fun _ ↦ .sparseRow) (f := fun _ ↦ bagRows)
    fun _ _ h ↦ h.signedRows

end GroupOptimization.GroupSFM.Machine.Run
