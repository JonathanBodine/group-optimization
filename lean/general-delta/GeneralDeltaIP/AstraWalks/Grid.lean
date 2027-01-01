module

public import GeneralDeltaChallenges.AstraWalksGrid
public import GroupOptimization.Elementary.Bramble
import all GroupOptimization.Elementary.Unrooted
import GroupOptimization.Digraph.ResidualOrdering
import GroupOptimization.Digraph.WallSubdivision

/-! # The digraph lemmas used to build a wall, including loop erasure. -/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open DirectedPaths LinkageWall BrambleWall RootedWall FenceClosure FenceTraversals
open OrderedReturns OuterReturns Elementary

public theorem menger : Menger := fun D ↦ setMenger D

public theorem ordering : Ordering := by
  intro V _ _ D r U H _ sub rel
  obtain ⟨b,ord,step,exc⟩ := residualOrdering D r U H sub rel
  refine ⟨residualTime b,residualCut b,?_,?_⟩
  · intro x y h
    obtain ⟨_,a,c,d⟩ := step x y h
    exact ⟨a.trans c,fun h ↦ (d h).trans_le c⟩
  intro a
  obtain ⟨size,mem,one,fin⟩ := exc a
  refine ⟨size,mem,one,?_,fin⟩
  intro x y edge miss early
  by_contra! late
  exact miss (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (ord.2 (.inr x) (.inl y) (Or.inr edge)).trans early,late⟩)

public theorem traversals : Traversals := by
  intro s hs
  obtain ⟨k,w,_,_,hk,hw,f⟩ := FenceTraversals.explicit.{0} s hs
  exact ⟨k,w,hk,hw,f⟩

public theorem linkedEnds : LinkedEnds := by
  intro k hk
  obtain ⟨_,_,_,_,_,n,_,_,_,hn,f⟩ := LinkedFence.explicit.{0} k hk
  refine ⟨n,hn,?_⟩
  intro V _ _ D F wl
  obtain ⟨R,hR,minor,_⟩ := f V D F wl
  exact ⟨R,hR,minor⟩

public theorem thirds : Thirds := by
  intro k hk
  obtain ⟨m,_,hm,f⟩ := OuterReturns.explicit.{0} k hk
  exact ⟨m,hm,f⟩

public theorem doubledGrid : DoubledGrid := fun _ h ↦ wallOfDoubledMinor h

variable {V : Type} {D : Digraph V} {r : ℕ}

private def plain (U : Linkage D r) : Linkage (eraseLoops D).val r :=
  ⟨fun i ↦ ⟨⟨(U.paths i).verts,(U.paths i).nonempty,join_chain (U.paths i).chain
    (show (U.paths i).verts.Pairwise (· ≠ ·) from (U.paths i).nodup).isChain⟩,
    (U.paths i).nodup⟩,U.disjoint⟩

private def liftLink (U : Linkage (eraseLoops D).val r) : Linkage D r :=
  ⟨fun i ↦ ⟨⟨(U.paths i).verts,(U.paths i).nonempty,
    (U.paths i).chain.imp fun _ _ e ↦ e.1⟩,(U.paths i).nodup⟩,U.disjoint⟩

private theorem plainContacts (q : ℕ) (hq : 2 ≤ q) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V)
      (A : Finset V) (p r : ℕ) (P : Linkage D p) (Q : Linkage D r),
      1 ≤ p → WellLinked D A → AnchoredAt Q A → RelMinimal P Q.arcGraph →
      CommonContacts P Q (contactRows q) (contactCols q * p) → Nonempty (WallSubdivision D q) := by
  obtain ⟨z,K,ez,eK,_,_,law⟩ := LinkageWall.explicit.{0} q hq
  subst z K
  intro V _ _ D A p r P Q hp wl anc rel meet
  have well : WellLinked (eraseLoops D).val A := by
    intro S T s t eq
    obtain ⟨U,a,b⟩ := wl S T s t eq
    exact ⟨plain U,a,b⟩
  obtain ⟨⟨U,u,v⟩,⟨W,w,x⟩⟩ := anc
  exact (law V (eraseLoops D) A p r (plain P) (plain Q) hp well
    ⟨⟨plain U,u,v⟩,⟨plain W,w,x⟩⟩ rel meet).map fun z ↦
      z.map (Function.Embedding.refl V) (fun e ↦ e.1)

public theorem dense : Dense := by
  intro q hq
  obtain ⟨z,K,ez,eK,hz,hK,_⟩ := LinkageWall.explicit.{0} q hq
  subst z K
  exact ⟨_,_,hz,hK,plainContacts q hq⟩

private theorem splitBramble (q z K : ℕ) (hq : 2 ≤ q) (hz : 1 ≤ z) (hK : 1 ≤ K) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) (ℬ : Finset (Finset V)),
      SimpleIsIntersectingBramble D ℬ → SimpleHittingNumberGe ℬ (hitting q z K) →
        Nonempty (WallSubdivision D q) ∨ LinkageAlternative D z K := by
  obtain ⟨T,rfl,_,law⟩ := BrambleWall.explicit.{0} q z K hq hz hK
  intro V _ _ D ℬ br big
  rcases law V (eraseLoops D) ℬ (bramble br) big with w | ⟨A,p,r,P,Q,hp,wl,anc,rel,meet⟩
  · exact .inl (w.map fun z ↦ z.map (Function.Embedding.refl V) fun e ↦ e.1)
  obtain ⟨⟨U,u,v⟩,⟨W,w,x⟩⟩ := anc
  refine .inr ⟨A,p,r,liftLink P,liftLink Q,hp,?_,
    ⟨⟨liftLink U,u,v⟩,⟨liftLink W,w,x⟩⟩,rel,meet⟩
  intro S T s t eq
  obtain ⟨L,a,b⟩ := wl S T s t eq
  exact ⟨liftLink L,a,b⟩

public theorem dichotomy : Dichotomy := by
  intro q z K hq hz hK
  obtain ⟨T,rfl,pos,_⟩ := BrambleWall.explicit.{0} q z K hq hz hK
  exact ⟨_,pos,splitBramble q z K hq hz hK⟩

public theorem wallFromOrder {q : ℕ} (hq : 2 ≤ q) [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (br : SimpleIsIntersectingBramble D B)
    (big : SimpleHittingNumberGe B (hitting q (contactRows q) (contactCols q))) :
    Nonempty (WallSubdivision D q) := by
  obtain ⟨z,K,ez,eK,hz,hK,_⟩ := LinkageWall.explicit.{0} q hq
  subst z K
  rcases splitBramble q _ _ hq hz hK V D B br big with w | ⟨A,p,r,P,Q,hp,wl,anc,rel,meet⟩
  · exact w
  exact plainContacts q hq V D A p r P Q hp wl anc rel meet

end GroupOptimization.GeneralDeltaIP.AstraWalks
