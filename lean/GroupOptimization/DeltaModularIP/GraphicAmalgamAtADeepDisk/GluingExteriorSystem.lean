import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.ContractingEdgesOfDisjointCyclesHelpers
import GroupOptimization.DeltaModularIP.GraphicAmalgamAtADeepDisk.ThickeningArcsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical

variable {E F V Θ Θ₁ R J : Type} {d n : ℕ}

open GraphicReadouts (Relation)
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs

variable {Γ : Multigraph V E}

variable {k : ℕ}

open UniqueMinor renaming pathWidth → pw

/-! ## Statements in Appendix D.24 -/

open Shared

/-! ## Separation at the input cycle -/

section

local notation "ϕ" => testsAtLinkedBoundary_aux_sphere

private theorem gluingExteriorSystem_aux_vertex (δ : Drawing Γ) (C : Γ.Cycle) (v : V) :
    δ.point v ∈ δ.curve C ↔ v ∈ range C.vertex := by
  constructor
  · intro h
    obtain ⟨_,⟨i,rfl⟩,hit⟩ := Set.mem_iUnion₂.mp h
    have hv := (δ.vertices v _).mp hit
    rcases contractingEdgesOfDisjointCycles_aux_step C i with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at hv <;>
      rcases hv with rfl | rfl <;> exact Set.mem_range_self _
  rintro ⟨i,rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨C.edge i,Set.mem_range_self _,(δ.vertices _ _).mpr ?_⟩
  rcases C.follows i with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl a.symm
  exact .inr b.symm

/-- An edge incident with a vertex strictly inside a cycle stays in its closed disk.
The open arc cannot cross the cycle. For a loop its sole vertex is already inside,
so the entire loop is disjoint from the frontier. -/
private theorem gluingExteriorSystem_aux_inside (δ : Drawing Γ) (C : Γ.Cycle)
    (B : Set Sphere) (closed : IsClosed B) (fr : frontier B = δ.curve C)
    (e : E) (v : V) (hit : δ.point v ∈ δ.edge e) (inside : δ.point v ∈ interior B) :
    δ.edge e ⊆ B := by
  have away : e ∉ range C.edge := by
    intro he
    have hf : δ.point v ∈ frontier B := fr.symm.subset (Set.mem_iUnion₂.mpr ⟨e,he,hit⟩)
    exact hf.2 inside
  have meet (z) (hz : z ∈ δ.edge e) (hf : z ∈ frontier B) :
      z ∈ ({δ.point (Γ.left e),δ.point (Γ.right e)} : Set Sphere) := by
    obtain ⟨g,hg,hz'⟩ := Set.mem_iUnion₂.mp (fr.subset hf)
    exact δ.meet e g (fun eq ↦ away (eq.symm ▸ hg)) ⟨hz,hz'⟩
  obtain ⟨S,pre,sub,dis⟩ : ∃ S : Set Sphere,
      IsPreconnected S ∧ δ.edge e ⊆ closure S ∧ Disjoint S (frontier B) := by
    have sh := δ.shape e
    split at sh
    · next loop =>
      refine ⟨δ.edge e,?_,subset_closure,Set.disjoint_left.mpr ?_⟩
      · obtain ⟨m,u,tr⟩ := sh.1
        obtain ⟨_,g,hc,_,eq,_⟩ := testsAtLinkedBoundary_aux_loop tr
        rw [← (ϕ).isPreconnected_image,← eq]
        exact isPreconnected_range hc
      intro z hz hf
      have vv : v = Γ.left e := ((δ.vertices v e).mp hit).elim id (fun h ↦ h.trans loop.symm)
      have he := meet z hz hf
      rw [loop,Set.pair_eq_singleton] at he
      apply hf.2
      rw [Set.mem_singleton_iff.mp he,← loop,← vv]
      exact inside
    let S := δ.edge e \ {δ.point (Γ.left e),δ.point (Γ.right e)}
    obtain ⟨_,_,_,_,_,conn,cl⟩ := Disk.DrawingFacts.arcFacts (testsAtLinkedBoundary_aux_arc sh).1
    have im : ϕ '' S = (ϕ '' δ.edge e) \ {ϕ (δ.point (Γ.left e)),ϕ (δ.point (Γ.right e))} := by
      unfold S
      rw [Set.image_sdiff (ϕ).injective, Set.image_pair]
    refine ⟨S,?_,?_,Set.disjoint_left.mpr fun z h f ↦ h.2 (meet z h.1 f)⟩
    · rw [← (ϕ).isPreconnected_image,im]
      exact conn.isPreconnected
    have he : closure S = δ.edge e := by
      apply Set.image_injective.mpr (ϕ).injective
      rw [Homeomorph.image_closure,im]
      exact cl
    exact he.symm.subset
  obtain ⟨z,hz,hs⟩ := mem_closure_iff.mp (sub hit) (interior B) isOpen_interior inside
  have only : S ⊆ interior B := by
    apply pre.subset_of_closure_inter_subset isOpen_interior ⟨z,hs,hz⟩
    rintro x ⟨hx,hx'⟩
    exact by_contra fun n ↦ Set.disjoint_left.mp dis hx' ⟨closure_mono interior_subset hx,n⟩
  exact sub.trans (closure_minimal (only.trans interior_subset) closed)

private theorem gluingExteriorSystem_aux_separation (G : Readings E V)
    (I : Set E) (θ : Θ ↪ V) (sub : I ⊆ G.edges) (deep : G.DeepDisk I θ n) :
    ∃ O, G.Separation I θ O := by
  obtain ⟨_,δ,D,rim,C,B,_,_,fr,bd,cycles,_,theta,labels⟩ := deep
  obtain ⟨_,hd,front,within⟩ := cycles 0
  have closed : IsClosed (B 0) := thickeningArcs_aux_closed hd
  let O := {v | δ.point v ∉ B 0}
  have atFront (v) : δ.point v ∈ frontier (B 0) ↔ v ∈ range θ := by
    rw [front,theta]
    exact gluingExteriorSystem_aux_vertex δ _ _
  have outside (v) (out : δ.point v ∉ interior (B 0)) : v ∈ O ∪ range θ := by
    by_cases hv : δ.point v ∈ B 0
    · exact .inr ((atFront v).mp ⟨subset_closure hv,out⟩)
    exact .inl hv
  refine ⟨O,sub,fun i h ↦ h (closed.frontier_subset ((atFront _).mpr (Set.mem_range_self i))),
    ?_,?_,?_⟩
  · intro v hv
    have point : δ.point v ∈ frontier D := fr.symm.subset
      ((gluingExteriorSystem_aux_vertex δ rim v).mpr (bd.subset hv))
    exact .inl fun hit ↦ point.2 (within hit)
  · intro e he
    let j : G.edges := ⟨e,sub he⟩
    have contained : δ.edge j ⊆ B 0 := labels.subset (show j ∈ G.inside I from he)
    exact ⟨fun h ↦ h (contained ((δ.vertices _ j).mpr (.inl rfl))),
      fun h ↦ h (contained ((δ.vertices _ j).mpr (.inr rfl)))⟩
  intro e he
  let j : G.edges := ⟨e,he.1⟩
  have out (v) (hit : δ.point v ∈ δ.edge j) : v ∈ O ∪ range θ := by
    apply outside
    intro hin
    have contained := gluingExteriorSystem_aux_inside δ (C 0) (B 0) closed front j v hit hin
    exact he.2 (show j ∈ G.inside I from labels.symm.subset contained)
  exact ⟨out _ ((δ.vertices _ j).mpr (.inl rfl)),out _ ((δ.vertices _ j).mpr (.inr rfl))⟩

end

/-- Equation (D.5), Gluing the exterior system to the inside. In a deep disk or
an apex grid the space consists exactly of the pairs (w,∇a') compatible at the
interface. Adding the two zero extensions writes the pair on the original labels. -/
theorem gluingExteriorSystem [Fintype E] [Fintype V] [Fintype Θ]
    (G : Readings E V) (I : Set E) (θ : Θ ↪ V) (n : ℕ) (hn : 1 ≤ n)
    (h : (I ⊆ G.edges ∧ G.DeepDisk I θ n) ∨
      ∃ O, G.Separation I θ O ∧ G.ApexWithLevels I θ O n) :
    ∀ z, z ∈ G.space ↔ ∃ (w : Bits E) (a' : Bits V),
      Sum.elim w (a' ∘ θ) ∈ G.exterior I θ ∧ z = w + insideDifferences G.Γ I a' := by
  obtain ⟨O,sep⟩ : ∃ O, G.Separation I θ O := by
    rcases h with ⟨sub,deep⟩ | ⟨O,sep,_⟩
    · exact gluingExteriorSystem_aux_separation G I θ sub deep
    exact ⟨O,sep⟩
  let H : Shared.Scenery.Scene E V :=
    ⟨G.Γ.left, G.Γ.right, G.edges, G.boundary, G.extra, G.free, G.extra_zero,
      G.free_zero, G.invariant⟩
  have div : Shared.Scenery.Divide H I θ O :=
    ⟨sep.edges, θ.injective, sep.off, sep.boundary, sep.inner, sep.outer⟩
  have split := (Shared.Scenery.splitResult H I θ O div).2.2.2
  have inside (a : Bits V) :
      Shared.Relations.phys E Θ
        (Shared.PairRepair.edgeRead H.a H.b θ I a) = insideDifferences G.Γ I a := by
    funext e
    change Shared.PairRepair.edgeRead H.a H.b θ I a (.inl e) = _
    by_cases he : e ∈ I <;>
      simp [Shared.PairRepair.edgeRead, insideDifferences, he]
    rfl
  intro z
  change z ∈ Shared.Scenery.total H ↔ _
  rw [split, Shared.PairRepair.matchSpec]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, u, hu, agree, rfl⟩
    refine ⟨Shared.Relations.phys E Θ u, a, ?_, ?_⟩
    · change a ∘ θ = Shared.Relations.marks E Θ u at agree
      rw [agree]
      have eq : Sum.elim (Shared.Relations.phys E Θ u)
          (Shared.Relations.marks E Θ u) = u := by
        funext i
        cases i <;> rfl
      rw [eq]
      exact hu
    rw [inside, add_comm]
  rintro ⟨w, a, hw, rfl⟩
  refine ⟨_, ⟨a, rfl⟩, Sum.elim w (a ∘ θ), hw, rfl, ?_⟩
  rw [inside, add_comm]
  rfl

end GroupOptimization.DeltaModularIP.DiskAmalgam
end
