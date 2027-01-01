import GeneralDeltaIP.AstraDisk.Branches
import GeneralDeltaIP.LinkageCapacity.Results

/-! # Trimming the disjoint supports just before the grid -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Scenery WallGraph
open scoped Classical

namespace Levels

variable {E V K : Type} {m n k : ℕ} {G : Scene E V} {S : Set E} {O : Set V}
    {f : V → ℕ} {o : V} {π : V → K} {g : Option (Grid.Vertex n) → K}
    {P : Fin (n+1) → Set K} {x : V} {i : Fin (n+1)}


variable {R : Option (Grid.Vertex n) → Set V} {H : Set E}
    {p : Fin (m+1) → V} {t : Fin (n+1) → V} {B : Set V}

lemma trimLast {X : Set V} {y : V} (k : Tied G.a G.b S X) (m : x ∈ X) (l : y ∈ X)
    (ne : x ≠ y) :
    ∃ Y ⊆ X \ {y}, x ∈ Y ∧ Tied G.a G.b S Y ∧ ∃ z ∈ Y, Adj G.a G.b S z y := by
  let Y := WallGraph.sector G.a G.b S (X \ {y}) {x}
  have one : Tied G.a G.b S {x} := by
    exact fun w _ _ p _ q ↦ congrArg w ((mem_singleton_iff.mp p).trans (mem_singleton_iff.mp q).symm)
  have p := makeComponent G.a G.b S (X \ {y}) {x} (singleton_subset_iff.mpr ⟨m,ne⟩) one
  have start : x ∈ Y := p.contains rfl
  refine ⟨Y,p.within,start,p.tied,?_⟩
  by_contra no
  have sub : X ⊆ Y := k.closed Y m start fun i _ hi j hj edge ↦
    p.extend i hi j ⟨hj,by rintro (rfl : j = y); exact no ⟨_,hi,edge⟩⟩ edge
  exact (p.within (sub l)).2 rfl

structure RouteTo (G : Scene E V) (R : Option (Grid.Vertex n) → Set V)
    (t : Fin (n+1) → V) (f : V → ℕ) (i : Fin (n+1)) (Y : Set V) : Prop where
  start : ∃ x ∈ Y, f x = 2*(n+1)
  high : ∀ x ∈ Y, 2*(n+1) ≤ f x
  off : Y ⊆ plain R
  tied : Tied G.a G.b G.graph Y
  last : ∃ z ∈ Y, Adj G.a G.b G.graph z (t i)
  shared : (Terrace.slice (plain R) f (3*(n+1))).Nonempty

def runEdges (G : Scene E V) (H : Set E) (f : V → ℕ) (n : ℕ) :=
  Terrace.induced G.a G.b H {x | 2*(n+1) ≤ f x}

lemma trimRoute (h : Terrace.Layered G S p H {o}ᶜ f o t R)
    (a : Outside G S (plain R) f o n)
    {X : Set V} (k : Tied G.a G.b (runEdges G H f n) X) (m : x ∈ X)
    (eq : f x = 2*(n+1)) (endpt : range t ∩ X = {t i}) :
    ∃ Y ⊆ X, RouteTo G R t f i Y := by
  have target := (endpt.ge (mem_singleton _)).2
  have ne : x ≠ t i := by
    rintro rfl
    have l := h.inside _ _ (h.tops i)
    omega
  obtain ⟨Y,sub,mem,j,z,pz,e,he,edge⟩ := trimLast k m target ne
  have all := (Terrace.spread _ _ _ _ k).resolve_left (fun u ↦ ne (u m target))
  have bound (w) (u : w ∈ Y) : w ∈ plain R ∧ 2*(n+1) ≤ f w := by
    have info : w ∈ vertices G.a G.b H ∧ 2*(n+1) ≤ f w := by
      rcases all (sub u).1 with ⟨e,l,rfl⟩|⟨e,l,rfl⟩
      · exact ⟨.inl ⟨_,l.1,rfl⟩,l.2.1⟩
      exact ⟨.inr ⟨_,l.1,rfl⟩,l.2.2⟩
    exact ⟨fun b ↦ (sub u).2 (endpt.le ⟨h.touch ⟨info.1,b⟩,(sub u).1⟩),info.2⟩
  have inc : runEdges G H f n ⊆ G.graph := fun _ l ↦ h.edges l.1
  refine ⟨Y,sub.trans sdiff_subset,⟨x,mem,eq⟩,fun w u ↦ (bound w u).2,fun _ u ↦ (bound _ u).1,
    j.more inc,⟨z,pz,e,inc he,edge⟩,z,(bound _ pz).1,?_⟩
  have no : t i ∉ insert o (plain R) := by
    rintro (l|l)
    · have z := h.grid.apart _ _ _ (h.tops i) (l.symm ▸ h.apex)
      contradiction
    exact l (mem_iUnion.mpr ⟨_,h.tops i⟩)
  have used : e ∈ S := by
    by_contra bad
    have hit := a.low e ⟨inc he,bad⟩
    exact no (edge.elim (fun l ↦ l.2 ▸ hit.2) (fun l ↦ l.1 ▸ hit.1))
  have hit := a.high e used
  exact edge.elim (fun l ↦ l.1 ▸ hit.1) (fun l ↦ l.2 ▸ hit.2)

end Levels

end GroupOptimization.GeneralDeltaIP.Astra.Disk
