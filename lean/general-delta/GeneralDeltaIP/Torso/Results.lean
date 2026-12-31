import GeneralDeltaChallenges.Torso
import GeneralDeltaIP.WallGraphSector.Results

/-! # Components outside the torso and traces of connected sets -/

namespace GroupOptimization.GeneralDeltaIP.Torso

open WallGraph

theorem maximal : Maximal := by
  intro E V a b H A Z
  constructor
  · intro T sub live tied
    have comp := makeComponent a b H (A \ Z) T sub tied
    exact ⟨_,⟨live.mono comp.contains,comp.within,comp.tied,comp.extend⟩,comp.contains⟩
  rintro T U t u ⟨x,hx,hy⟩
  exact Set.Subset.antisymm
    (t.tied.closed U hx hy (fun i _ hi j hj ↦ u.full i hi j (t.inside hj)))
    (u.tied.closed T hy hx (fun i _ hi j hj ↦ t.full i hi j (u.inside hj)))

theorem trace : Trace := by
  intro E V a b H A Z S sub tied w onRoad z hz v hv
  let K : Set V := {x | (x ∈ Z ∧ w z = w x) ∨
    ∃ T, Region a b H A Z T ∧ x ∈ T ∧
      ∃ p ∈ S, p ∈ fringe a b H Z T ∧ w z = w p}
  have move (p q : V) (hp : p ∈ S ∩ Z) (hq : q ∈ S ∩ Z)
      (via : Adj a b H p q ∨ ∃ T, Region a b H A Z T ∧
        p ∈ fringe a b H Z T ∧ q ∈ fringe a b H Z T) : w p = w q := by
    by_cases eq : p = q
    · exact congrArg w eq
    exact onRoad p hp q hq ⟨(p,q),⟨hp.2,hq.2,eq,via⟩,Or.inl ⟨rfl,rfl⟩⟩
  have reach : S ⊆ K := by
    apply tied.closed K hz.1 (Or.inl ⟨hz.2,rfl⟩)
    rintro x hx (⟨xz,eq⟩ | ⟨T,t,xt,p,hp,pf,eq⟩) y hy edge
    · by_cases yz : y ∈ Z
      · exact Or.inl ⟨yz,eq.trans (move x y ⟨hx,xz⟩ ⟨hy,yz⟩ (Or.inl edge))⟩
      have single : Tied a b H {y} := by
        rintro _ _ _ rfl _ rfl
        rfl
      obtain ⟨U,u,base⟩ := (maximal a b H A Z).1 {y}
        (Set.singleton_subset_iff.mpr ⟨sub hy,yz⟩) (Set.singleton_nonempty y) single
      have yu := base (Set.mem_singleton y)
      exact Or.inr ⟨U,u,yu,x,hx,⟨xz,y,yu,edge.flip⟩,eq⟩
    by_cases yz : y ∈ Z
    · have yf : y ∈ fringe a b H Z T := ⟨yz,x,xt,edge⟩
      exact Or.inl ⟨yz,eq.trans (move p y ⟨hp,pf.1⟩ ⟨hy,yz⟩ (Or.inr ⟨T,t,pf,yf⟩))⟩
    exact Or.inr ⟨T,t,t.full x xt y ⟨sub hy,yz⟩ edge,p,hp,pf,eq⟩
  rcases reach hv.1 with h | ⟨T,t,vt,_⟩
  · exact h.2
  exact ((t.inside vt).2 hv.2).elim

end GroupOptimization.GeneralDeltaIP.Torso
