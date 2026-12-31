import GeneralDeltaChallenges.FlapsReplace
import GeneralDeltaIP.FlapsOnly.Results
import GeneralDeltaIP.FlapsDetect.Results

/-! # Exact clique lists and compatible products -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

theorem allPairsOf (different : Distinct) (find : Detect) (necessary : Only) :
    AllPairs := by
  intro E C V M D s l r joined comp
  constructor
  · intro c g
    constructor
    · intro hg
      obtain ⟨x,hx,y,hy,ne,rfl⟩ := necessary D c g hg
      obtain ⟨j,rfl,eq⟩ := comp.all c x hx y hy ne
      obtain ⟨a,b,h⟩ := comp.ends j
      exact ⟨j,rfl,((different D _ _ a _ b h).2 x hx y hy ne).mpr eq⟩
    rintro ⟨j,rfl,rfl⟩
    obtain ⟨a,b,h⟩ := comp.ends j
    exact find D joined _ _ a _ b h
  intro i j eq same
  obtain ⟨a,b,h⟩ := comp.ends i
  obtain ⟨x,y,k⟩ := comp.ends j
  unfold links at same
  rw [← eq] at x y same
  exact comp.unique i j eq (((different D _ _ a _ b h).2 _ x _ y k).mp same)

theorem compatibleRange : CompatibleRange := by
  intro E C V M D s l r comp x y
  have cut (h : C → Bits V) :
      LinearMap.pi (links D s l r) (marks E (Port D) (both D h)) = projected s l r h := by
    funext i
    exact (relatives D).2.2 _ _ (comp.ends i).1 _ (comp.ends i).2.1 h
  constructor
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨_,⟨h,rfl⟩,rfl,cut h⟩
  rintro ⟨_,⟨h,rfl⟩,rfl,eq⟩
  exact ⟨h,rfl,(cut h).symm.trans eq⟩

theorem allPairs : AllPairs := allPairsOf distinct detect only

theorem substitute : Substitute := by
  intro E C V M _ _ D s l r joined comp U W source target
  have eq := compatibleRange D s l r comp
  refine ⟨Port D,C,inferInstance,inferInstance,D.tag,owner D,display D,s,links D s l r,
    product D,allPairs D s l r joined comp,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := target y hy
    obtain ⟨v,_,_,hv⟩ := (eq x y).mp hx
    exact ⟨_,hv⟩
  ext x
  rw [source]
  constructor
  · rintro ⟨y,hy,ok⟩
    obtain ⟨v,hv,hx,hy'⟩ := (eq x y).mp ok
    exact ⟨v,⟨hv,show LinearMap.pi (links D s l r) (marks E (Port D) v) ∈ W by
      rwa [hy']⟩,hx⟩
  rintro ⟨v,⟨hv,hy⟩,hx⟩
  exact ⟨_,hy,(eq x _).mpr ⟨v,hv,hx,rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Flaps
