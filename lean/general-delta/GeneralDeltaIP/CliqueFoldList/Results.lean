import GeneralDeltaIP.CliqueFoldList.Basic
import GeneralDeltaIP.CliqueTracePins.Results
import GeneralDeltaIP.CliqueRead.Results

/-! # Reading the interior links after folding and pinning -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Binary Matrix Function
open scoped Classical

theorem foldList : FoldList := by
  intro E M _ _ k U A tag f g R O r h duality split sep release
  choose J slot rel using release
  let P := {e | e ∈ J (tag e)}
  let T := inners (boundary A tag f) R
  let q (z : Wire T r) := slot z.val.1 z.target
  have duality' : dual U = fold A f O ⊓ LinearMap.ker f ⊓ LinearMap.ker g := by
    rwa [FoldList.kernels]
  obtain ⟨read,realize⟩ := tracePins U (fold A f O) P f g duality'
    (FoldList.independent split sep rel)
  have value (x) (hx : x ∈ center U P) (p u) (tr : Traced (fold A f O) f g x p u)
      (z : Wire T r) :
      x (q z) = p z.source + p z.target + h z.val.1 z.target ⬝ᵥ u := by
    obtain ⟨here,_,w,hw,sub,one,fw,gw⟩ :=
      (rel z.val.1).link z.target z.property.1 z.property.2
    have loc : LocalWord (fold A f O) P tag (q z) w := by
      refine ⟨hw.1,one,?_⟩
      intro e he
      rcases sub he with eq|mem
      · subst e
        exact ⟨.inl rfl,rfl⟩
      have cell : tag e = z.val.1 := (rel z.val.1).inside mem
      have same : tag (q z) = z.val.1 := here
      exact ⟨.inr (show e ∈ J (tag e) by rwa [cell]),cell.trans same.symm⟩
    exact (loc.dot hx).symm.trans ((tr w loc.1).trans (by rw [fw,gw,ScalarChoices.pair_dot]; rfl))
  refine ⟨P,q,?_,?_⟩
  · intro x hx
    obtain ⟨p,u,tr⟩ := read x hx
    exact ⟨p,u,value x hx p u tr⟩
  intro p u
  obtain ⟨x,hx,tr⟩ := realize p u
  exact ⟨x,hx,value x hx p u tr⟩

end GroupOptimization.GeneralDeltaIP.Clique
