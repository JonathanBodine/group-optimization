import GeneralDeltaChallenges.RuralPeel
import GeneralDeltaIP.RuralRails.Results
import GeneralDeltaIP.RuralFork.Results
import GeneralDeltaIP.RuralBridge.Results
import GeneralDeltaIP.RuralObstruct.Results
import GeneralDeltaIP.RuralInner.Results
import GeneralDeltaIP.RuralShort.Results

/-! # Excluding forks and peeling the exposed path -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open Torso

theorem noFork : NoFork := by
  intro E V _ m n a b H A p w walk sub r four unc feeds i j k ij jk S T fork
  obtain ⟨P,M,Q,rails⟩ := sections a b H A p walk sub i j k ij jk
  obtain ⟨q,R,theta,inside,exits⟩ := bridgeOf both splitExit firstHit
    a b H A (A \ Set.range p) _ _ _ _ _ w P M Q S T
    Set.sdiff_subset rails fork feeds unc
  obtain ⟨size,choices⟩ := three a b H q R theta
  exact obstruction a b H A (body q R) r q four unc inside size exits choices

theorem peelOf (outer : Outer) : Peel := by
  intro E V _ m n a b H A p w walk ps ws inj r four unc feeds
  let f := Fin.append p w
  have path : Set.range p ⊆ Set.range f := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castAdd n,Fin.append_left ..⟩
  have old : Set.range r ⊆ Set.range f := by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero =>
      simp only [r,ring,Fin.cons_zero]
      exact path (Set.mem_range_self _)
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        simp only [r,ring,Fin.cons_succ,Fin.cons_zero]
        exact path (Set.mem_range_self _)
      | succ i =>
        simp only [r,ring,Fin.cons_succ]
        exact ⟨i.natAdd (m+2),Fin.append_right ..⟩
  constructor
  · intro U sub live
    have small : U ⊆ A \ Set.range r :=
      fun x hx ↦ ⟨(sub hx).1,fun h ↦ (sub hx).2 (old h)⟩
    refine (four U small live).trans (Set.ncard_le_ncard ?_)
    rintro x ⟨hx,y,hy,e,he,edge⟩
    have off : y ∉ Set.range p := fun h ↦ (sub hy).2 (path h)
    refine ⟨hx,y,hy,e,⟨he,?_⟩,edge⟩
    rcases edge with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact Or.inl off
    exact Or.inr off
  by_contra cross
  obtain ⟨i,j,k,l,S,T,ij,jk,kl,dis,left,right⟩ :=
    normalize a b (shed a b H p) A f inj cross
  have arcs : RimCross a b (shed a b H p) A f (f i) (f j) (f k) (f l) :=
    ⟨S,T,dis,left,right⟩
  rcases lt_or_ge k.val (m+2) with early | late
  · obtain ⟨u,v,z,B,C,uv,vz,fork⟩ :=
      inner a b H A p w inj ws feeds i j k l ij jk kl early arcs
    exact noFork a b H A p w walk ps four unc feeds u v z uv vz B C fork
  exact outer a b H A p w walk ps ws inj unc i j k l ij jk kl late arcs

end GroupOptimization.GeneralDeltaIP.Rural
