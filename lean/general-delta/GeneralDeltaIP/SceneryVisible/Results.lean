import GeneralDeltaChallenges.SceneryWindow
import GeneralDeltaIP.SceneryPin.Results

/-! # Ordinary gradient readings on the contracted window -/

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Relations Block PairRepair Exterior Strip Linkage Replication
open scoped Classical

variable {E V I M N : Type} {G : Scene E V} {S A B P : Set E}
    {p : M → V} {j : I → E} {X : Set V}

private theorem pin_restrict (T : Relations.Rel E M) (v : M → N) (P : Set E) :
    center (restrictTo v T) (Sum.inl '' P) = restrictTo v (center T (Sum.inl '' P)) := by
  ext z
  change z ∈ center (restrictTo v T) (Sum.inl '' P) ↔
    boundaryMap E (read (ZMod 2) v) z ∈ center T (Sum.inl '' P)
  rw [mem_cut,mem_cut]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · rintro pin _ ⟨e,he,rfl⟩
    exact pin _ ⟨e,he,rfl⟩
  · rintro pin _ ⟨e,he,rfl⟩
    exact pin _ ⟨e,he,rfl⟩

private theorem projected (v : M → N) (D : Set E) (sub : A ∪ B ⊆ G.graph \ S)
    (strict : Strict G S p A B P j X) :
    copies (stripSystem (restrictTo v (shore G S p)) D A B) (Sum.inl ∘ j) =
      WallGraph.graph (G.a ∘ j) (G.b ∘ j) := by
  have active (i) : j i ∈ G.graph \ S := by
    apply sub
    rcases strict.labels (Set.mem_range_self i) with ha | hb
    · exact .inl ha.1
    · exact .inr hb.1
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have mem := (mem_cut.mp hz).1
    obtain ⟨⟨x,t⟩,eq⟩ := Submodule.mem_comap.mp mem
    refine ⟨x,?_⟩
    funext i
    have hit : wave G (G.graph \ S) x t.val (j i) = z (.inl (j i)) :=
      congrFun eq (.inl (j i))
    rw [wave,ite_eq_left (active i)] at hit
    exact hit
  · rintro ⟨x,rfl⟩
    let w := X.indicator x
    let z : Bits (E ⊕ N) := Sum.elim (wave G (G.graph \ S) w 0) 0
    have extra : G.extra w = 0 := G.outside w 0 fun u hu ↦
      Set.indicator_of_notMem (Set.disjoint_right.mp strict.rim hu) x
    refine ⟨z,mem_cut.mpr ⟨?_,?_⟩,?_⟩
    · refine Submodule.mem_comap.mpr ⟨(w,0),?_⟩
      funext t
      cases t with
      | inl => rfl
      | inr i => exact Set.indicator_of_notMem (strict.roots i) x
    · rintro _ ⟨e,he,rfl⟩
      change wave G (G.graph \ S) w 0 e = 0
      by_cases h : e ∈ G.graph \ S
      · obtain ⟨l,r⟩ := strict.away e ⟨h,he.2⟩
        simp [wave,w,h,l,r]
      · rw [wave,ite_eq_right h,extra]
        exact zero_add _
    · funext i
      change wave G (G.graph \ S) w 0 (j i) = x (G.a (j i)) + x (G.b (j i))
      obtain ⟨l,r⟩ := strict.inside i
      simp only [wave,w,ite_eq_left (active i),Set.indicator_of_mem l,Set.indicator_of_mem r]

theorem visibleOf (windowFix : WindowFix) : Visible := by
  intro E V I M N G S p v D A B P c j X window hc strict
  obtain ⟨sub,fixed,roots⟩ := windowFix window hc
  refine ⟨Sum.inl ∘ j, Sum.inl_injective.comp strict.injective, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    simpa [leftOver] using strict.labels (Set.mem_range_self i)
  · rw [stripSystem, ← cut_union, Set.union_comm, cut_union,
      ← Set.image_inter Sum.inl_injective, pin_restrict, ← shorePin hc S p sub fixed roots]
    exact projected v D window.graph strict

end GroupOptimization.GeneralDeltaIP.Scenery
