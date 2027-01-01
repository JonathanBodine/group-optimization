import GeneralDeltaChallenges.Paper3Boundary
import GeneralDeltaIP.AngularFinish.Results
import GeneralDeltaIP.CylinderTest.Results

/-!
# Contraction to the prescribed perimeter vertices
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Boundary

open PairRepair Interpolation Matrix SquareTest CyclicTest WallGraph

variable {I J E L V F M N : Type} {m n d k c h t : ℕ}

variable {a b : I → V} {l r : J → M} {s t' : E → N} {P : M → Set V} {Q : N → Set M}

def flat (P : M → Set V) (Q : N → Set M) (i : N) := {v | ∃ u ∈ Q i, v ∈ P u}

theorem flatten (hP : Model a b Set.univ l r P) (hQ : Model l r Set.univ s t' Q) :
    Model a b Set.univ s t' (flat P Q) := by
  have link (u w : M) (hit : Adj l r Set.univ u w) :
      ∃ x ∈ P u, ∃ y ∈ P w, Adj a b Set.univ x y := by
    rcases hit with ⟨e,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact hP.crosses e
    obtain ⟨x,hx,y,hy,i,mem,edge⟩ := hP.crosses e
    exact ⟨y,hy,x,hx,i,mem,edge.symm⟩
  constructor
  · intro i
    obtain ⟨x,hx⟩ := hQ.live i
    obtain ⟨y,hy⟩ := hP.live x
    exact ⟨y,x,hx,hy⟩
  · rintro i j v ⟨x,hx,hv⟩ ⟨y,hy,hv'⟩
    have := hP.apart _ _ _ hv hv'
    subst y
    exact hQ.apart _ _ _ hx hy
  · intro i w steady
    choose f hf using hP.live
    have val (u : M) (hu : u ∈ Q i) (x : V) (hx : x ∈ P u) : w x = w (f u) :=
      hP.tied u w (fun v hv t ht ↦ steady v ⟨u,hu,hv⟩ t ⟨u,hu,ht⟩) x hx _ (hf u)
    have same : ∀ u ∈ Q i, ∀ v ∈ Q i, w (f u) = w (f v) := by
      apply hQ.tied i (w ∘ f)
      intro u hu v hv hit
      obtain ⟨x,hx,y,hy,adj⟩ := link u v hit
      exact (val u hu x hx).symm.trans
        ((steady _ ⟨u,hu,hx⟩ _ ⟨v,hv,hy⟩ adj).trans (val v hv y hy))
    rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩
    exact (val u hu x hx).trans ((same u hu v hv).trans (val v hv y hy).symm)
  · intro e
    obtain ⟨u,hu,v,hv,hit⟩ := hQ.crosses e
    obtain ⟨x,hx,y,hy,edge⟩ := link u v hit
    exact ⟨x,⟨u,hu,hx⟩,y,⟨v,hv,hy⟩,edge⟩

open Cylinder LinkedTest

/-- Contract the unselected gaps through the whole cylinder before
folding its successive shells. -/
theorem rootedModel [Fintype I] [Fintype V] {p : Fin (d+1) → V}
    (large : 2 ≤ m) (many : 4*(m+1) ≤ d+1) (A : Annulus a b p (m+1))
    (j : Rim m ↪o Fin (d+1)) :
    ∃ (u : Fin (d+1) → Rim m) (B : Grid.Vertex (m+1) → Set V),
      Exterior.groups (m := 4*m+3) j u ∧
      Model a b Set.univ Interior.left Interior.right B ∧ ∀ i, p i ∈ B (boundary (u i)) := by
  obtain ⟨F,_,n,k,y,c,e,q,r,A,atlas,nest,fences,paths,nested⟩ := A
  obtain ⟨P,hP,root⟩ := Angular.tube atlas (by omega) A nest fences paths nested
  obtain ⟨u,grp⟩ := Exterior.groupGaps (m := 4*m+3) j
  have hQ := grouped (m+1) j u grp
  obtain ⟨hR,top⟩ := shellModel m
  exact ⟨u,_,grp,flatten (flatten hP hQ) hR,fun i ↦
    ⟨contacts (m+1) (u i),top (u i),contacts (m+1) i,⟨rfl,rfl⟩,root i⟩⟩

end Boundary

end GroupOptimization.GeneralDeltaIP.Paper.S3
