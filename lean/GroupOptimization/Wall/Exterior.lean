module

public import GroupOptimization.Wall.Ports

/-!
# Exterior walks for all kernels in one graph

For each character the selected walk only has to avoid its own
deletion set. The union of all selected exterior arc sets retains
the same ports, vertex intersection, and arc disjointness.
-/

@[expose] public section

namespace GroupOptimization.Wall

open GainGraphs WallAccess Sizes Finset
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G} {A B X : Finset V}
  {F R : Finset E} [AddCommGroup G] {K : AddSubgroup G} {w m h b n : ℕ}

theorem extend_walk (h : F ⊆ R) (P : Walk (onArcs D F))
    (ha : P.start ∈ A) (hb : P.finish ∈ B) (hx : P.Avoids X) (hp : P.gain ∉ K) :
    ∃ Q : Walk (onArcs D R), Q.start ∈ A ∧ Q.finish ∈ B ∧ Q.Avoids X ∧ Q.gain ∉ K := by
  let f : ArcRelabel (onArcs D F) (onArcs D R) :=
    ⟨fun e ↦ ⟨e.val,h e.property⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  exact ⟨f.walk P,ha,hb,fun x hv ↦ hx x (f.verts P ▸ hv),
    (show (f.walk P).gain = P.gain from f.walk_gain (AddMonoidHom.id G) (fun _ ↦ rfl) P) ▸ hp⟩

variable [Fintype G] [Fintype V] [Fintype E] {W : InteriorWall D w}

/-- The second wall routing outcome for Theorem 1.3, stated for the switched graph. -/
def ReturnsOutside (D : GainMultidigraph V E G) : Prop :=
  ∃ (K : AddSubgroup G) (F R : Finset E) (A B : Finset V),
    K ≠ ⊤ ∧ Separated D F R A B ∧
    RealizesReturns (onArcs D R) A B (Fintype.card (G ⧸ K)-1) K ∧
    ∀ X : Finset V, X.card ≤ 2 * (Fintype.card (G ⧸ K)-2) →
      ∀ χ : Character K, χ ≠ 1 →
        ∃ Z : Walk (onArcs D F), Z.start ∈ A ∧ Z.finish ∈ B ∧ Z.Avoids X ∧
          Z.gain ∉ characterKernel K χ

theorem Family.survives (r : Ready W m h K) (hm : 2 ≤ m) (hj : Fintype.card G ≤ m)
    {χ : Test K} (f : Family W m χ) (hc : CleanBand f.selected b n)
    (hx : X.card ≤ 2 * (Fintype.card (G ⧸ K)-2)) :
    ∃ P : Walk (onArcs D (exteriorArcs W f.selected b n)),
      P.start ∈ WallAccess.ports W b n true univ ∧ P.finish ∈ WallAccess.ports W b n false univ ∧
      P.Avoids X ∧ P.gain ∉ characterKernel K χ.val := by
  let L : Overgroup f.upper := ⟨f.upper,le_rfl,f.proper⟩
  have hK := ((characterLaw K).2.2 χ.val χ.property).1.trans f.contains
  have hq := Fintype.card_le_of_surjective _ (QuotientAddGroup.mk'_surjective K)
  have hr := r.room hm
  obtain ⟨_,_,_,P,Q,Z,ha,_,_,_,hb,_,hz,hz',havoid,hgain,_⟩ :=
    survivingPiece W f.marked hc (fun e he ↦ hK (r.gains e he))
      L (f.lifted L).2.2.2 X (by omega) (by omega)
  exact ⟨Z,hz ▸ ha,hz' ▸ hb,havoid,fun hg ↦ hgain (f.contains hg)⟩

theorem Ready.exterior (r : Ready W m h K) (hm : 2 ≤ m)
    (hj : Fintype.card G ≤ m) : ReturnsOutside D := by
  let F (χ : Test K) := (r.family hm hj χ).some
  obtain ⟨b,_,_,hret,hclean⟩ := r.reserve hm hj F
  let n := returnHeight K h
  let S (χ : Test K) := exteriorArcs W (F χ).selected b n
  have : Nonempty (Test K) := Fintype.card_pos_iff.mp (by
    rw [test_card]
    have := quotient_card_gt_one r.proper
    omega)
  refine ⟨K,univ.biUnion S,bandArcs W b n,WallAccess.ports W b n true univ,
    WallAccess.ports W b n false univ,r.proper,Separated.union ?_,hret,?_⟩
  · exact fun χ ↦ separated W (F χ).marked (hclean χ)
  intro X hx χ hn
  let t : Test K := ⟨χ,hn⟩
  obtain ⟨Z,ha,hb,hz,hg⟩ := (F t).survives r hm hj (hclean t) hx
  exact extend_walk (fun _ he ↦ mem_biUnion.mpr ⟨t,mem_univ _,he⟩) Z ha hb hz hg

end GroupOptimization.Wall
