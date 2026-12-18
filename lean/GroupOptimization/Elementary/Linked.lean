module

public import GroupOptimization.Elementary.Whole
public import GroupOptimization.Elementary.Setup
public import GroupOptimization.Statements.LinkedFence
import all GroupOptimization.EP.WellLinkedFence

/-!
# A linked fence of elementary size suffices

The number of distinct interval records is bounded before choosing any
linkage. Reuse LinkedFence's equal-gap and strict-gap arguments at the sizes
from the explicit selection and GridRows grid.
-/

namespace GroupOptimization.Elementary

open GroupOptimization.OrderedReturns

@[expose] public section

def linkSize (k : ℕ) :=
  let s := fence k
  let d := (s+1)*(s+1)
  linked (gridRows d) (gridCols d) s

namespace Small

variable {α : Type*} {s x y z : α → ℕ}

theorem linked (u : Small s x) (w : Small s y) (p : Small s z) :
    Small s (fun i ↦ Elementary.linked (x i) (y i) (z i)) := by
  have one := const (s := s) 1
  have two := const (s := s) 2
  have four := const (s := s) 4
  have d := (two.mul u).mul (w.add p)
  have g := d.add (u.add p)
  have r := g.add (((two.mul p).add two).mul p)
  have N := (((two.mul w).mul ((u.add p).choose x)).mul ((u.add p).choose z))
  have len := (const 3).max ((((two.mul w).mul r).add u).max
    ((w.mul ((two.mul r).add one)).add p))
  have h := (d.comparisons len (u.add p)).mul (two.pow g)
  have height := (p.add one).mul ((two.mul p).add (const 8))
  have width := (h.add two).max ((r.add one).mul p)
  have e := (two.mul ((two.mul N).add four)).mul r
  have gap := ((two.mul ((two.mul r).add four)).add one).add ((e.add one).mul (height.add four))
  exact ((r.add one).add ((e.add one).mul width)).add (((two.mul N).add four).mul gap)

theorem linkSize (h : Small s x) : Small s (fun i ↦ Elementary.linkSize (x i)) := by
  have d := (h.fence.add (.const 1)).mul (h.fence.add (.const 1))
  exact d.gridRows.linked d.gridCols h.fence

end Small
end
end GroupOptimization.Elementary

namespace GroupOptimization.LinkedFence

open GroupOptimization.DirectedPaths GroupOptimization.FenceClosure GroupOptimization.OrderedReturns GroupOptimization.Elementary
open scoped Classical

universe u

public theorem explicit :
  ∀ k : ℕ, 1 ≤ k → ∃ s : ℕ, 2 ≤ s ∧ ExteriorClosure.{u} k s ∧
    ∃ p w n : ℕ, n = linkSize k ∧ 0 < p ∧ 0 < w ∧ 1 ≤ n ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V)
        (F : AlternatingFence D (6*n) (3*n)),
        WellLinked D (F.cols.starts ∪ F.cols.ends) →
          ∃ R : Linkage D n, FullReturn F R ∧
            HasButterflyMinor (F.withReturns fun i ↦ (R.paths i).toDirWalk) (CylindricalGrid k) ∧
            ClosureCases F R k s p w := by
  classical
  intro k hk
  obtain ⟨s,es,hs,close,threshold⟩ := OrderedReturns.explicit.{u} k hk
  have hd : 0<side s := Nat.mul_pos (by omega) (by omega)
  obtain ⟨p,w,ep,ew,hp,hw,grid⟩ := GridRows.explicit.{u} (side s) hd
  obtain ⟨size,h,n,en,_,_,_,rn,setup⟩ := threshold p w (by omega) (by omega)
  have hn : 1 ≤ n := by
    unfold returnCount keptCount at rn
    omega
  have size_eq : n = linkSize k := by rw [en, ep, ew, es]; rfl
  refine ⟨s,hs,close,p,w,n,size_eq,by omega,by omega,hn,?_⟩
  intro V _ _ D F linked
  obtain ⟨full,analysis⟩ := setup V D F
  obtain ⟨R,hR⟩ := full linked
  obtain ⟨⟨selected,U,sub,lex⟩,analyze⟩ := analysis R hR
  obtain ⟨b,bJ,order,_,S,equal,strict⟩ := analyze selected U sub lex
  by_cases same : ∃ i : Fin (2*middleCount p w s+3), S.median i.castSucc = S.median i.succ
  · obtain ⟨i,eq⟩ := same
    have gap := equal i eq
    obtain ⟨_,_,_,_,_,_,_,box⟩ := equal i eq
    exact ⟨R,hR,closed_minor box,selected,U,sub,lex,b,_,_,S,order,Or.inl ⟨i,eq,gap⟩⟩
  have anti : StrictAnti S.median := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    exact lt_of_le_of_ne (S.descending (Fin.castSucc_le_succ i)) fun eq ↦ same ⟨i,eq.symm⟩
  obtain ⟨A,horizontal,middle,_,_,boxes,result⟩ := strict anti
  rcases result with closed | ⟨few,_,pick,B,clipB,_,there,back,selection⟩
  · obtain ⟨box,hbox,cert⟩ := closed
    exact ⟨R,hR,closed_minor cert,selected,U,sub,lex,b,_,_,S,order,
      Or.inr ⟨anti,boxes,Or.inl ⟨box,hbox,cert⟩⟩⟩
  obtain ⟨_,_,_,_,L,T,M,sel,src,ta,tv,_⟩ := selection
  obtain ⟨⟨col,hcol⟩,_⟩ := middle
  let Z := middleBand S
  let G := F.arcGraph ⊔ U.arcGraph
  have aclip : ClipsFrom A F.cols Z := ⟨col,fun j ↦ (hcol j).2.2⟩
  have bclip : ClipsFrom B U Z := ⟨pick,fun j ↦ (clipB j).2⟩
  have data : ((ClipsFrom L F.cols Z ∧ ClipsFrom M U Z) ∨
        (ClipsFrom L U Z ∧ ClipsFrom M F.cols Z)) ∧
      PairsOutside G Z s L M ∧ PairsOutside G Z s M L := by
    rcases src with ⟨hl,hm⟩ | ⟨hl,hm⟩
    · exact ⟨Or.inl ⟨clips_sub hl aclip,clips_sub hm bclip⟩,pairs_sub there hl hm,pairs_sub back hm hl⟩
    · exact ⟨Or.inr ⟨clips_sub hl bclip,clips_sub hm aclip⟩,pairs_sub back hl hm,pairs_sub there hm hl⟩
  have host : U.arcGraph ≤ F.arcGraph ⊔ R.arcGraph := by
    apply lex.1.2.2.trans
    apply sup_le_sup_left
    obtain ⟨f,hf⟩ := sub
    rintro x y ⟨i,hi⟩
    exact ⟨f i,hf i ▸ hi⟩
  have enough : NeedGrid V s p w := fun G P Q h ↦ grid V G p w P Q le_rfl le_rfl h
  obtain ⟨minor,closure⟩ := close_ordered hs close (by omega) enough F R U host L T M sel data.1
    ta tv data.2.1 data.2.2
  exact ⟨R,hR,minor,selected,U,sub,lex,b,_,_,S,order,
    Or.inr ⟨anti,boxes,Or.inr ⟨few,L,T,M,sel,data.1,ta,tv,closure⟩⟩⟩

end GroupOptimization.LinkedFence
