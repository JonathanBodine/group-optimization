import GroupOptimization.Wall.Quotient
import GroupOptimization.EP.QuotientWallBridge
import GeneralDeltaIP.FlowEqualityGeometry.Advance

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

open BrambleWall RootedWall
open private avoid_iff component component_spec scc_mem scc_strong from GroupOptimization.EP.QuotientWallBridge

variable {M : Rack f γ R h l t} {D : Digraph (State V)} {d e : Bool}
    {i : Fin t} {Y : Finset V} {Z : Finset (State V)}

def covers (M : Rack f γ R h l t) (d : Bool) (C : Finset (State V)) : Prop :=
  ∃ Y : Finset V, Y.card ≤ l ∧ ∀ j, j ∉ M.miss Y → M.pole j d ∈ C

def Swarm (M : Rack f γ R h l t) (K : ℕ) : Prop :=
  ∃ D ≤ inside f R, OneSheet D ∧ ∃ d, ∀ Z : Finset (State V), Z.card ≤ K →
    ∃ C, SimpleIsStronglyConnectedSet D C ∧ Disjoint C Z ∧ covers M d C

namespace Rack

def cone (M : Rack f γ R h l t) (i : Fin t) (X : Finset V) (d : Bool) (x : State V) : Prop :=
  ∃ j, j ∉ M.miss X ∧ Connect f (M.around i X) (M.pole j d) x

def graph (M : Rack f γ R h l t) (i : Fin t) (X : Finset V) (d : Bool) : Digraph (State V) :=
  ⟨fun x y ↦ (directed f).Adj x y ∧ M.cone i X d x ∧ M.cone i X d y⟩

theorem cone.mem (p : M.cone i X d x) : x.1 ∈ R := by
  obtain ⟨j,_,p⟩ := p
  exact (mem_sdiff.mp p.last.1).1

theorem graph_le (M : Rack f γ R h l t) (i X d) : M.graph i X d ≤ inside f R :=
  fun _ _ h ↦ ⟨h.2.1.mem,h.2.2.mem,h.1⟩

theorem sheet (fail : ¬ M.Turns i X d) : OneSheet (M.graph i X d) := by
  refine ⟨{x | M.cone i X d x},?_,fun _ _ h ↦ h.2⟩
  rintro x ⟨j,hj,a⟩ ⟨k,hk,b⟩
  have h := b.flip
  rw [mate_twice] at h
  exact fail ⟨_,hj,_,hk,a.trans h⟩

theorem shrink {i : Fin t} (inc : X ⊆ Y) : M.around i Y ⊆ M.around i X :=
  fun _ h ↦ ⟨sdiff_subset_sdiff (Subset.refl _) inc h.1,h.2⟩

theorem cone.link (p : M.cone i X d x) (h : Connect f (M.around i X) x y) :
    M.cone i X d y := by
  obtain ⟨j,hj,path⟩ := p
  exact ⟨j,hj,path.trans h⟩

private theorem walk (inc : X ⊆ Y) (clear : sites Z ⊆ Y) (p : M.cone i X d x)
    (h : Connect f (M.around i Y) x y) : WalkAvoiding (M.graph i X d) x y Z := by
  have free {v : State V} (hv : v.1 ∈ M.around i Y) : v ∉ Z :=
    fun hz ↦ (mem_sdiff.mp hv.1).2 (clear (mem_image_of_mem _ hz))
  apply avoid_iff.mpr
  refine ⟨free h.1,?_⟩
  obtain ⟨start,path⟩ := h
  induction path with
  | refl => exact .refl
  | tail path edge ih =>
    have a : Connect f (M.around i Y) x _ := ⟨start,path⟩
    have inG := p.link (a.mono (shrink inc))
    exact ih.tail ⟨⟨edge.1,inG,p.link ((show Connect f (M.around i Y) x _ from
      ⟨start,path.tail edge⟩).mono (shrink inc))⟩, free a.last,free edge.2⟩

theorem strong [Fintype V] (step : M.Advance i Y d e) (loop : M.Advance i Y e e)
    (sz : Y.card ≤ l) (inc : X ⊆ Y) (clear : sites Z ⊆ Y) :
    ∃ C, SimpleIsStronglyConnectedSet (M.graph i X d) C ∧ Disjoint C Z ∧ covers M e C := by
  obtain ⟨j,hj⟩ := M.clean _ sz
  have path {k r} (hk : k ∉ M.miss Y) (hr : r ∉ M.miss Y) :
      WalkAvoiding (M.graph i X d) (M.pole k e) (M.pole r e) Z :=
    walk inc clear ⟨j,fun h ↦ hj (M.mono inc h),(step _ hj _ hk).mono (shrink inc)⟩ (loop _ hk _ hr)
  have scc := component_spec (D := M.graph i X d) (avoid_iff.mp (path hj hj)).1
  exact ⟨_,scc_strong scc,disjoint_left.mpr fun _ h ↦ (scc_mem scc h).1,
    Y,sz,fun k hk ↦ mem_filter.mpr ⟨mem_univ _,path hj hk,path hk hj⟩⟩

end Rack

theorem swarm [Fintype V] [Fintype I] [Fintype G] {H : AddSubgroup G} {K b : ℕ}
    (M : Rack f γ R h l t) (pack : (lift (Set.range f)).Pack univ p)
    (bound : Fintype.card G ≤ h) (keep : Stays f γ R H l)
    (rich : enough t (b+2*K) (colors h)) (small : 3*(b+2*K) ≤ l)
    (neg : ¬ Goal f γ R H p h b) : Swarm M K := by
  by_contra no
  suffices amplify : ∀ i (X : Finset V), X.card ≤ b → ∀ d, ¬ M.Turns i X d →
      ∃ Y : Finset V, Y.card ≤ b+2*K ∧ ¬ M.Move i Y by
    obtain ⟨B,_,fail⟩ := select (M := M) pack bound keep rich (by omega) small neg
      (fun i X _ ↦ ¬ M.Move i X) amplify
    obtain ⟨j,go⟩ := B.advance keep
    exact fail j go
  intro i X sz d miss
  let D := M.graph i X d
  have one (e : Bool) : ∃ Z : Finset (State V), Z.card ≤ K ∧
      ¬ ∃ C, SimpleIsStronglyConnectedSet D C ∧ Disjoint C Z ∧ covers M e C := by
    by_contra bad
    exact no ⟨D,M.graph_le _ _ _,Rack.sheet miss,e,fun Z h ↦
      by_contradiction fun fail ↦ bad ⟨Z,h,fail⟩⟩
  choose Z size stop using one
  let Y := X ∪ sites (Z true) ∪ sites (Z false)
  have bound : Y.card ≤ b+2*K := by
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add sz (card_image_le.trans (size true))))
      (card_image_le.trans (size false))).trans ?_)
    omega
  refine ⟨Y,bound,fun move ↦ ?_⟩
  obtain ⟨e,step,loop⟩ := move.loop d
  exact stop e (Rack.strong step loop (by omega)
    (subset_union_left.trans subset_union_left) (by
      cases e
      · exact subset_union_right
      · exact subset_union_right.trans subset_union_left))

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
