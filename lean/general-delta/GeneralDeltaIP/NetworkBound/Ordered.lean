import GeneralDeltaChallenges.Mesh
import GeneralDeltaIP.Topological.Results
import GeneralDeltaIP.CriticalLift.Sites

/-! # An order strictly increasing along all nontrivial connections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {U I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {A B C : Set V} {x y z : State V} {R X : Finset V}
    {h w m n b c s k : ℕ} {M : Mesh f h w}

theorem order_connections [Fintype V]
    (clear : ∀ S : Finset V, (S : Set V) ⊆ A → ¬ SiteCycle f S) :
    ∃ t : State V → ℕ, ∀ ⦃x y⦄, Connect f A x y → x ≠ y → t x < t y := by
  let Y := univ.filter fun v : State V ↦ v.1 ∈ A
  have acyclic (S) (sub : S ⊆ Y) (live : Packing.Live (directed f) S) : False := by
    refine clear (sites S) ?_ ⟨S,live,rfl⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (sub hx)).2
  obtain ⟨t,_,order⟩ := topological (directed f) Y acyclic
  refine ⟨t,?_⟩
  rintro x y ⟨hx,path⟩ ne
  have start : x ∈ Y := mem_filter.mpr ⟨mem_univ _,hx⟩
  have along {z} (p : Transit f A x z) : z ∈ Y ∧ (x = z ∨ t x < t z) := by
    induction p with
    | refl => exact ⟨start,Or.inl rfl⟩
    | tail _ e ih =>
      have endpt : _ ∈ Y := mem_filter.mpr ⟨mem_univ _,e.2⟩
      have lt := order _ ih.1 _ endpt e.1
      exact ⟨endpt,Or.inr (ih.2.elim (fun eq ↦ eq.symm ▸ lt) (fun h ↦ h.trans lt))⟩
  exact (along path).2.resolve_left ne

end GroupOptimization.GeneralDeltaIP.Flow
