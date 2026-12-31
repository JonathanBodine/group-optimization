import GeneralDeltaChallenges.LiftGrid
import GeneralDeltaIP.TorsoLift.Results

/-! # Lifting a connected retained set together with all incident regions -/

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open WallGraph Torso

theorem enlarge : Enlarge := by
  intro E V a b H U Z X zu xz tied B
  refine ⟨?_,Set.Subset.antisymm ?_ (fun _ hx ↦ ⟨Or.inl hx,xz hx⟩),?_⟩
  · rintro x (hx | ⟨T,reg,_,h⟩)
    · exact zu (xz hx)
    exact (reg.inside h).1
  · rintro x ⟨hx | ⟨T,reg,_,h⟩,hz⟩
    · exact hx
    exact ((reg.inside h).2 hz).elim
  have sub : expand a b H U Z X ⊆ B := by
    rintro x (hx | ⟨T,reg,⟨p,hp,_⟩,h⟩)
    · exact Or.inl hx
    exact Or.inr ⟨T,reg,⟨p,hp.2,hp.1⟩,h⟩
  intro w flat x hx y hy
  have link (v) (hv : v ∈ B) : ∃ p ∈ X, w v = w p := by
    rcases hv with h | ⟨T,reg,hit,h⟩
    · exact ⟨v,h,rfl⟩
    have inside : T ⊆ B := fun _ hu ↦ Or.inr ⟨T,reg,hit,hu⟩
    obtain ⟨p,⟨_,u,hu,edge⟩,hp⟩ := hit
    have eq := reg.tied w (fun i hi j hj ↦ flat i (inside hi) j (inside hj)) v h u hu
    exact ⟨p,hp,eq.trans (flat u (inside hu) p (Or.inl hp) edge)⟩
  obtain ⟨p,hp,xp⟩ := link x hx
  obtain ⟨q,hq,yq⟩ := link y hy
  have conn := (Torso.lift a b H U Z X zu xz tied).2.2
  have eq := conn w (fun i hi j hj ↦ flat i (sub hi) j (sub hj)) p (Or.inl hp) q (Or.inl hq)
  exact xp.trans (eq.trans yq.symm)

theorem touching : Touch := by
  rintro E V a b H U Z X S _ xz su tied ⟨z,hz,zz⟩ ⟨v,hv,h | ⟨T,reg,⟨x,xf,hx⟩,vt⟩⟩
  · exact Or.inl ⟨v,⟨hv,xz h⟩,h⟩
  have exit : (S ∩ fringe a b H Z T).Nonempty := by
    by_contra miss
    have all : S ⊆ T := by
      apply tied.closed T hv vt
      intro i _ hi j hj edge
      refine reg.full i hi j ⟨su hj,?_⟩ edge
      exact fun h ↦ miss ⟨j,hj,h,i,hi,edge⟩
    exact (reg.inside (all hz)).2 zz
  obtain ⟨y,hy,yf⟩ := exit
  by_cases eq : y = x
  · exact Or.inl ⟨y,⟨hy,yf.1⟩,eq.symm ▸ hx⟩
  exact Or.inr ⟨y,⟨hy,yf.1⟩,x,hx,(y,x),⟨yf.1,xf.1,eq,Or.inr ⟨T,reg,yf,xf⟩⟩,Or.inl ⟨rfl,rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.LiftGrid
