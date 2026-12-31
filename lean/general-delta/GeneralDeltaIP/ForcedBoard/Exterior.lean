import GeneralDeltaIP.ForcedBoard.Anchors
import GeneralDeltaIP.ForcedBoard.Select

/-! # One exterior digraph for all selected segments -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}
variable {p k : ℕ} {B : ℕ → ℕ} {L : Fin r → List (State V)}
variable {d t : ℕ} {A : Finset V}

theorem inside_display (f : I → Dart V) (R : Finset V) : Displays f (inside f R) := by
  refine ⟨fun _ _ h ↦ h.2.2,?_⟩
  rintro x y ⟨a,b,i,h⟩
  refine ⟨b,a,i,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨mate_twice _,mate_twice _⟩

theorem exterior_display (h : Displays f D) (W) : Displays f (exterior D W) := by
  refine ⟨fun _ _ a ↦ h.1 a.1,fun x y a ↦ ⟨h.2 a.1,?_,a.2.1⟩⟩
  rw [mate_twice]
  exact a.2.2

theorem on_segment (L : Fin r → List (State V)) (i : Fin r) :
    (L i).toFinset ⊆ forward L :=
  fun _ hx ↦ mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

theorem Sheet.shrink {T : Finset (State V)} (h : Sheet S) (sub : T ⊆ S) : Sheet T :=
  fun x hx m ↦ h x (sub hx) (sub m)

theorem Sheet.opposite (h : Sheet S) : Sheet (S.image mate) := by
  intro x hx m
  obtain ⟨y,my,rfl⟩ := mem_image.mp hx
  obtain ⟨z,mz,e⟩ := mem_image.mp m
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  exact h _ my (inj e ▸ mz)

theorem same_sites (S : Finset (State V)) : sites (S.image mate) = sites S := by
  rw [sites,image_image]
  rfl

theorem forward_select (L : Fin t → List (State V)) (e : Fin r ↪ Fin t) :
    forward (L ∘ e) ⊆ forward L := by
  intro v hv
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
  exact on_segment L (e i) h

theorem home_only {i : Fin r} {M : List (State V)}
    (other : ∀ j, i ≠ j → Disjoint (used M) (used (L j)))
    (hx : x ∈ M) (site : x.1 = y.1) (hy : y ∈ forward L) : y ∈ (L i).toFinset := by
  obtain ⟨j,_,onPath⟩ := mem_biUnion.mp hy
  by_cases eq : i = j
  · exact eq.symm ▸ onPath
  exact (disjoint_left.mp (other _ eq) (show x.1 ∈ used M from
    List.mem_toFinset.mpr (List.mem_map_of_mem hx)) (site.symm ▸ (show y.1 ∈ used (L j) from
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp onPath))))).elim

end GroupOptimization.GeneralDeltaIP.Flow
