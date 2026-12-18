module

public import GroupOptimization.Wall.Exterior
public import GroupOptimization.Wall.OpenPacking

/-!
# Return paths, exterior walks and the prescribed gain

Wall routing for Theorem 1.3. A realization fixes the particular parallel arcs
of the given wall. In the second outcome the potential, arc sets,
ports and subgroup are all fixed before deletions and characters.
-/

@[expose] public section

namespace GroupOptimization.Wall

open LinkageWall GainGraphs WallAccess PackingTransversals Sizes
open scoped Classical

universe u v z

variable {V : Type u} {E : Type v} {G : Type z} {D : GainMultidigraph V E G}
  [AddCommGroup G] [Fintype V] [Fintype E] [Fintype G] {m : ℕ}

/-- Wall routing for Theorem 1.3 at the explicit parameters N and q. -/
theorem route (hm : 2 ≤ m) (hj : Fintype.card G ≤ m)
    {T : WallSubdivision D.digraph (q m)} (H : Realization T)
    (hc : Closing (D := D) T (N m)) :
    gainSpectrum (onArcs D H.arcs) = Set.univ ∨
      ∃ φ : V → G, ReturnsOutside (switched D φ) := by
  by_cases ho : gainSpectrum (onArcs D H.arcs) = Set.univ
  · exact Or.inl ho
  obtain ⟨φ,_,_,_,_,hr⟩ := square hm hj H hc ho
  exact Or.inr ⟨φ,hr.exterior hm hj⟩

/-- The quotient cut from GainGraphs would destroy the required character
access. The deletion bound in this step is in terms of |G/K|. -/
theorem ReturnsOutside.full (hr : ReturnsOutside D) : gainSpectrum D = Set.univ := by
  obtain ⟨K,F,R,A,B,_,hs,ht,ha⟩ := hr
  let U := onArcs D F
  let Y := onArcs D R
  apply Set.eq_univ_of_forall
  intro ρ
  by_contra hρ
  have omitted := omissionFromReturns A B (Fintype.card (G ⧸ K)-1) K hs.ports
    _ Y hs.shared.subset ht ρ (fun h ↦ hρ (combine_spectrum_subset F R h))
  obtain ⟨δ,hδ⟩ := exists_liftsPDeriv V F
  obtain ⟨hw,hcut,_⟩ := exteriorCutLaw U K hs.ports hδ ρ
  obtain ⟨χ,hn,_,X,Y,_,hc,hw⟩ := hcut (hw omitted)
  obtain ⟨Z,hA,hB,hZ,hg⟩ := ha (X ∪ Y) hc χ hn
  exact hg (hw Z hA hB hZ)

theorem full_of_closing (hm : 2 ≤ m) (hj : Fintype.card G ≤ m)
    {T : WallSubdivision D.digraph (q m)} (hc : Closing (D := D) T (N m)) :
    gainSpectrum D = Set.univ := by
  obtain ⟨H⟩ := realizes T
  rcases route hm hj H hc with ho | ⟨φ,hr⟩
  · exact Set.eq_univ_of_forall fun g ↦
      spectrum_subset_of_embedding (D := onArcs D H.arcs) (D' := D)
        id Function.injective_id Subtype.val (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (ho ▸ Set.mem_univ g)
  · exact ((switchingLaw (D := D)).1 φ).2.symm.trans hr.full

end GroupOptimization.Wall
