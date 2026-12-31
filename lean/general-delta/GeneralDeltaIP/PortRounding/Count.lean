import GeneralDeltaIP.PortRounding.Parity
import GeneralDeltaIP.PortRounding.Defect
import GeneralDeltaIP.CriticalLift.Packing
import GeneralDeltaIP.RobustMarks.Remove

/-! # Distinct odd remnants have disjoint physical supports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {D : Digraph (State V)} {U : Type} {E : U → U → Prop} {A : Finset U}

variable {B : Finset (Finset (State V))}

theorem Remnants.separate (h : Remnants (Edge D) S B) {L M : Finset (State V)}
    (m : L ∈ B) (n : M ∈ B) (diff : L ≠ M) : Disjoint (sites L) (sites M) := by
  obtain ⟨dis,miss⟩ := h.2.1 L m M n diff
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,eq⟩ := mem_image.mp hw
  rcases mate_cases eq with rfl|e
  · exact disjoint_left.mp dis hx hy
  exact miss x hx y hy (Or.inl e)

theorem Remnants.size [Fintype V] (h : Remnants (Edge D) S B) (showD : Displays f D)
    (pack : (lift (Set.range f)).Pack univ k) : B.card ≤ k := by
  let e := (Fintype.equivFin B).symm
  have bound := negative_limit pack (Fintype.card B) (fun i ↦ sites (e i).val)
    (fun i ↦ noOddSheet f D showD _ (h.1 _ (e i).property).2)
    (fun i j ne ↦ h.separate (e i).property (e j).property
      (fun same ↦ ne (e.injective (Subtype.ext same))))
  simpa using bound

theorem round_ports (odd : OddRemnants) : PortRounding := by
  intro V I _ f D showD p pack S cover
  obtain ⟨B,h⟩ := odd _ (fun _ _ e ↦ showD.symmetric e) S cover
  obtain ⟨X,sub,le,matched⟩ := h.defects
  refine ⟨X,sub,le.trans (h.size showD pack),?_⟩
  convert matched using 1
  congr 2
  exact Subsingleton.elim ..

end GroupOptimization.GeneralDeltaIP.Flow
