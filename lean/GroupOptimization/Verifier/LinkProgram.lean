import GroupOptimization.Verifier.BagProgram
import GroupOptimization.Verifier.Tests
import GroupOptimization.Verifier.LinkRows

/-!
# Costed link and projection tests

Sign choices are unrolled over three Boolean constants. A prescribed
assignment is read only at occurring labels, without an allocation
indexed by the largest name in the stream.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open StarRefinement Polyhedra Verifier
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {T : Ω → SumTree} {l k : Ω → Link}
  {a : Ω → ℕ}

theorem cutDifference (hl : SP E (fun u ↦ .signedLink (l u)))
    (hk : SP E (fun u ↦ .signedLink (k u))) :
    SP E (fun u ↦ .sparseRow ([(label (k u).left,1),(label (k u).right,-1)],
      if (k u).id = (l u).id then 1 else 0)) := by
  have h₁ := hk.fst.snd.fst.labelSymbol.termSymbol (intOne E)
  have hz : SP E (fun _ ↦ .rat ((-1 : ℤ) : ℚ)) := (oneQ E).negQ.congr fun _ ↦ by simp
  have h₂ := hk.fst.snd.snd.labelSymbol.termSymbol hz
  have h := (hk.fst.fst.sameName hl.fst.fst).iteQ (oneQ E) (zeroQ E)
  exact (h₁.consTerm h₂.oneTerm).makeRow (h.congr fun _ ↦ by simp)

theorem linkCut (ht : SP E (fun u ↦ .signedTree (T u)))
    (hl : SP E (fun u ↦ .signedLink (l u))) :
    SP E (fun u ↦ .bit (decide (Verifier.Cut (T u) (l u)))) := by
  have h : SP E (fun u ↦ .rows (cutTest (T u) (l u))) :=
    ht.snd.listMap (B := fun _ ↦ Row) (d := fun _ ↦ .sparseRow)
      fun _ r hk ↦ (hl.pull r).cutDifference hk
  exact h.consistent.iff fun _ ↦ cut_iff

theorem linkKey (hl : SP E (fun u ↦ .signedLink (l u))) (i : ℕ) :
    SP E (fun u ↦ .rat (key (l u) i)) :=
  hl.snd.listAt (a := fun _ ↦ 0) (const E i) ((zeroQ E).congr fun _ ↦ by simp)

theorem signedOne (E : Env Ω) (s : Bool) :
    SP E (fun _ ↦ .rat ((signed s 1 : ℤ) : ℚ)) := by
  have h : SP E (fun _ ↦ .bit s) := by cases s; exact no E; exact yes E
  exact h.signInt (intOne E)

theorem signPattern (hl : SP E (fun u ↦ .signedLink (l u))) (s t v : Bool)
    (ha : SP E (fun u ↦ .rat (a u))) :
    SP E (fun u ↦ .rat (pattern (l u) s t v (a u))) := by
  have h₁ := (ha.sameName (hl.linkKey 1)).iteQ (signedOne E t) (signedOne E v)
  have h₀ := (ha.sameName (hl.linkKey 0)).iteQ (signedOne E s) h₁
  exact ((ha.nameMem hl.snd).iteQ h₀ (zeroQ E)).congr fun _ ↦ by simp [pattern]

theorem portNames (ht : SP E (fun u ↦ .signedTree (T u))) :
    SP E (fun u ↦ .list (fun i : ℕ ↦ .rat i) (ports (T u))) :=
  ht.fst.flatList (α := fun _ ↦ ℕ) (enc := fun _ i ↦ .rat i)
    (f := fun _ (b : Bag) ↦ List.ofFn b.label)
    fun _ _ h ↦ h.snd.fst.fst.toList (e := fun _ i ↦ .rat i) (α := fun _ ↦ ℕ)
      (x := fun i : Steps (fun u ↦ (T u).bags.length) ↦ ((T i.1).bags.get i.2).label)

theorem linkLine (ht : SP E (fun u ↦ .signedTree (T u)))
    (hl : SP E (fun u ↦ .signedLink (l u))) :
    SP E (fun u ↦ .bit (decide (lineTest (T u) (l u)))) := by
  let P (u : Ω) (s t v : Bool) := Consistent (treeRows (T u) ++
    fixRows (T u) (pattern (l u) s t v))
  refine (existsFlag (E := E) (fun u s ↦ ∃ t v, P u s t v) ?_).iff fun _ ↦ Iff.rfl
  intro s
  refine existsFlag (fun u t ↦ ∃ v, P u s t v) fun t ↦ ?_
  refine existsFlag (fun u v ↦ P u s t v) fun v ↦ ?_
  have h : SP E (fun u ↦ .rows (fixRows (T u) (pattern (l u) s t v))) :=
    ht.portNames.listMap (B := fun _ ↦ Row) (d := fun _ ↦ .sparseRow)
      fun _ r ha ↦ ha.pinRow ((hl.pull r).signPattern s t v ha)
  exact (ht.allTreeRows.append h).consistent

theorem projectionBits {p n : Ω → ℕ} {A : ∀ u, Mat ℤ (p u) (n u)}
    (ht : SP E (fun u ↦ .signedTree (T u)))
    (hn : SP E (fun u ↦ .idx (n u))) (ha : SP E (fun u ↦ .mat ((A u).map Int.cast))) :
    SP E (fun u ↦ .bit (decide (projectionTests (T u) (A u)))) := by
  have hx := ht.allTreeRows
  refine (conj (E := E) (A := fun u ↦ ∀ j, Consistent (treeRows (T u) ++ free (p u) (unit (n u) j)))
    (B := fun u ↦ ∀ i, ¬Consistent (violation (A u) i :: treeRows (T u)))
    (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_).iff fun _ ↦ Iff.rfl
  · exact hn.all fun D r hj ↦ ((hx.pull r).append
      ((ha.len.pull r).liftRows (hn.pull r) hj)).consistent
  exact ha.len.all fun D r hi ↦
    (((hn.pull r).violationRow (ha.pull r) hi).consRow (hx.pull r)).consistent.neg

end GroupOptimization.GroupSFM.Machine.Run
