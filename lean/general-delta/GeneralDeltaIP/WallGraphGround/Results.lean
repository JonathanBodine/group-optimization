import GeneralDeltaIP.WallGraphCore.Results
import GeneralDeltaIP.WallGraphSector.Results
import GeneralDeltaIP.WallGraphRim.Results

/-! # Constructing a compass by vertex deletion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem onWall (W : Drawing a b X h) : outline W ⊆ Set.range W.nodes := by
  rintro _ ⟨t,_,rfl⟩
  exact ⟨t,rfl⟩

theorem ground : Ground := by
  intro M V a b X h W D high odd clear
  have sub : core W ⊆ (D ∪ outline W)ᶜ := by
    rintro v ⟨hv,no⟩ (del | out)
    · exact Set.disjoint_left.mp clear hv del
    exact no out
  have comp : Component a b Set.univ (D ∪ outline W)ᶜ (core W) (room W D) :=
    makeComponent a b _ _ _ sub ((coreTied a b X h W high odd).2.more (Set.subset_univ _))
  have wall : Set.range W.nodes ⊆ yard W D := by
    intro v hv
    by_cases onRim : v ∈ outline W
    · exact .inl onRim
    exact .inr (comp.contains ⟨hv,onRim⟩)
  have diff : yard W D \ outline W = room W D := by
    ext u
    exact ⟨fun h ↦ h.1.resolve_left h.2,fun h ↦ ⟨.inr h,fun o ↦ comp.within h (.inr o)⟩⟩
  refine ⟨comp,wall,diff,?_,fun _ hu ↦ .inl hu,
    (onWall W).trans (endsInside a b X h W (by omega)),?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro v (rim | inside) vd
    · exact Set.disjoint_left.mp clear (onWall W rim) vd
    exact comp.within inside (.inl vd)
  · rw [diff]
    have step (u) (hu : u ∈ room W D) (v) (edge : Adj a b Set.univ u v) :
        v ∈ yard W D ∪ D := by
      by_cases mem : v ∈ D ∪ outline W
      · exact mem.elim Or.inr (fun h ↦ .inl (.inl h))
      exact .inl (.inr (comp.extend u hu v mem edge))
    intro e touch
    have next : Adj a b Set.univ (a e) (b e) := ⟨e,trivial,.inl ⟨rfl,rfl⟩⟩
    exact touch.elim (fun h ↦ ⟨.inl (.inr h),step _ h _ next⟩)
      (fun h ↦ ⟨step _ h _ next.flip,.inl (.inr h)⟩)
  intro K boundary closed
  have carry (u) (hu : u ∈ yard W D) (hk : u ∈ K) (v) (hv : v ∈ yard W D)
      (edge : Adj a b Set.univ u v) : v ∈ K := by
    rcases edge with ⟨e,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact (closed e hu hv).mp hk
    exact (closed e hv hu).mpr hk
  obtain ⟨⟨corner,hc⟩,joined⟩ := drawingTied a b X h W high odd
  have inK := (joined.more (Set.subset_univ _)).closed K (onWall W hc) (boundary hc)
    (fun u hu hk v hv ↦ carry u (wall hu) hk v (wall hv))
  obtain ⟨z,hz⟩ := (coreTied a b X h W high odd).1
  exact Set.union_subset boundary (comp.tied.closed K (comp.contains hz) (inK hz.1)
    (fun u hu hk v hv ↦ carry u (.inr hu) hk v (.inr hv)))

theorem enclose : Enclose := by
  intro M V a b X h W D n high odd big clear no
  have prop := ground a b X h W D high odd clear
  have incl (i) : W.steps i ∈ insideEdges a b (yard W D) := by
    rcases W.reads i with ⟨e,f⟩ | ⟨e,f⟩ <;>
      exact ⟨prop.sub ⟨_,e.symm⟩,prop.sub ⟨_,f.symm⟩⟩
  let R : Drawing a b (insideEdges a b (yard W D)) h :=
    ⟨W.d,W.nodes,W.steps,W.vertices,W.edges,incl,W.reads⟩
  exact ⟨prop.zone.boundary,prop.diff.symm ▸ prop.comp.tied,h,high,big,odd,R,rfl,no⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
