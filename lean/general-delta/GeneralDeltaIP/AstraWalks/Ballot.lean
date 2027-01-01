import GeneralDeltaIP.AstraWalks.CommonSide
import GeneralDeltaIP.AstraWalks.Rings
import GroupOptimization.EP.QuotientWallBridge

/-! # Intersecting bramble of strict majorities -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Anchor
open AstraWalks.Returns.Mosaic Cuts
variable {O : Box r w} {i t u : Fin r} {j k : Fin w} {τ L N : ℕ} {pos : 0 < r}
  {T B : Finset (State V)} {side : Bool}

open BrambleWall RootedWall LinkageWall
open private component component_spec scc_strong scc_mem from GroupOptimization.EP.QuotientWallBridge

variable [Fintype V] {E : Fin n → State V} {Z : Finset (State V)}


def wins (E : Fin n → State V) (T : Finset (State V)) :=
  ∃ S : Finset (Fin n), n < 2*S.card ∧ ∀ i ∈ S, E i ∈ T

omit [Fintype V] in
theorem wins.meet (p : wins E T) (q : wins E B) : (T ∩ B).Nonempty := by
  obtain ⟨S,u,a⟩ := p
  obtain ⟨U,v,b⟩ := q
  by_contra h
  have d : Disjoint S U := disjoint_left.mpr fun i m k ↦
    h ⟨E i,mem_inter.mpr ⟨a i m,b i k⟩⟩
  have g := card_le_univ (S ∪ U)
  rw [card_union_of_disjoint d,Fintype.card_fin] at g
  omega

theorem ballot (h : Majority D E (sites Z)) :
    ∃ B, IsSCCAfter D Z B ∧ wins E B ∧ Disjoint B Z := by
  obtain ⟨S,k,b⟩ := h
  have t (i) (u : i ∈ S) (j) (v : j ∈ S) : WalkAvoiding D (E i) (E j) Z :=
    Avoid.walk (D := D) (P := fun x ↦ x.1 ∉ sites Z) (b i u j v)
      (fun _ a m ↦ a (mem_image_of_mem _ m))
  obtain ⟨i,u⟩ := card_pos.mp (show S.card > 0 by omega)
  have e : E i ∉ Z := fun m ↦ (b i u i u).1 (mem_image_of_mem _ m)
  have c := component_spec (D := D) e
  refine ⟨_,c,⟨S,k,?_⟩,disjoint_left.mpr fun _ h ↦ (scc_mem c h).1⟩
  exact fun j v ↦ mem_filter.mpr ⟨mem_univ _,t i u j v,t j v i u⟩

theorem ballotWall (h : ∀ X : Finset V, X.card ≤ L → Majority D E X)
    (hs : 2 ≤ s) (hq : s < q) (height : s+(s-1)*wallBound q ≤ L) :
    ∃ W : WallSubdivision D q, ∀ Z : Finset (State V), Z.card < s →
      ∃ T, IsSCCAfter D Z T ∧ wins E T ∧ ∃ i, ringVertices W i ⊆ (T : Set (State V)) := by
  let B := univ.filter fun T ↦ SimpleIsStronglyConnectedSet D T ∧ wins E T
  have a : SimpleIsIntersectingBramble D B :=
    ⟨fun _ m ↦ (mem_filter.mp m).2.1,
      fun _ m _ k ↦ (mem_filter.mp m).2.2.meet (mem_filter.mp k).2.2⟩
  have p : SimpleHittingNumberGe B (max 1 (s-1)*wallBound q) := by
    intro Z hit
    rw [max_eq_right (show 1 ≤ s-1 by omega)]
    by_contra! v
    obtain ⟨T,c,w,d⟩ := ballot (Z := Z) (h _ (card_image_le.trans (by omega)))
    obtain ⟨x,m⟩ := hit T (mem_filter.mpr ⟨mem_univ _,scc_strong c,w⟩)
    exact disjoint_left.mp d (mem_inter.mp m).1 (mem_inter.mp m).2
  obtain ⟨Q,g,W,r⟩ := rootedGrid q s (by omega) hq D B a p
  refine ⟨W,?_⟩
  intro Z e
  obtain ⟨c,u⟩ := g Z e
  obtain ⟨T,d,⟨S,k,v⟩,m⟩ := ballot (Z := Z) (h _ (card_image_le.trans (by omega)))
  have b : T ∈ B := mem_filter.mpr ⟨mem_univ _,scc_strong d,S,k,v⟩
  exact ⟨_,c,⟨S,k,fun i h ↦ u T b m (v i h)⟩,r Z e⟩

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
