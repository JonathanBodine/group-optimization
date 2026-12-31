import GeneralDeltaIP.CliqueSpokes.Plane

/-! # Moving a spoke and expressing a hub reading by two spokes -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function
open scoped Classical

theorem moveSpoke : MoveSpoke := by
  rintro E M _ _ k X t f g R Y vis i _ ⟨x,elem,rfl,u,one⟩
  have parity := Spokes.parity vis elem.1.1 one
  have nz : hub Y f g x ≠ 0 := by
    intro eq
    rw [eq] at parity
    simp at parity
  refine ⟨?_,parity,?_⟩
  · by_contra! many
    obtain ⟨sub,zero⟩ := vis.three i many x elem.1
    apply nz
    refine Prod.ext (funext fun j ↦ ?_) zero
    exact by_contra fun ne ↦ Set.disjoint_left.mp vis.apart (sub ne) j.property
  intro v hv
  by_cases same : v = u
  · exact ⟨x,elem,rfl,same.symm ▸ one⟩
  obtain ⟨y,z,ey,ez,ny,nz',eq⟩ := Spokes.split vis hv elem (one.other hv.2 same)
  have sum := (congrArg (hub Y f g) eq).trans (hub_add Y f g y z)
  by_cases yu : f y u = 0
  · have zu : f z u ≠ 0 := by
      have val := one.one
      rw [eq,map_add,Pi.add_apply,yu,zero_add] at val
      exact val ▸ one_ne_zero
    rw [Spokes.vanishes vis ez hv.2 one.1 same nz' zu,add_zero] at sum
    exact ⟨y,ey,sum.symm,Spokes.single vis ey hv.2 ny (sum ▸ nz)⟩
  rw [Spokes.vanishes vis ey hv.2 one.1 same ny yu,zero_add] at sum
  exact ⟨z,ez,sum.symm,Spokes.single vis ez hv.2 nz' (sum ▸ nz)⟩

theorem hubOnly : HubOnly := by
  rintro E M _ _ k X t f g R Y vis i ⟨v,hv⟩ x elem zero
  have miss (u) (hu : u ∈ R) : f x u = 0 :=
    (Set.indicator_of_mem hu (f x)).symm.trans (congrFun zero u)
  obtain ⟨y,z,ey,ez,ny,nz,eq⟩ := Spokes.split vis hv elem (miss v hv.2)
  have sum := (congrArg (hub Y f g) eq).trans (hub_add Y f g y z)
  have same : R.indicator (f y) = R.indicator (f z) := by
    apply Set.indicator_congr
    intro u hu
    have h := miss u hu
    rw [eq,map_add,Pi.add_apply] at h
    exact (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ h
  by_cases sy : Single R v (f y)
  · have sz : Single R v (f z) := ⟨hv.2,same.symm.trans sy.2⟩
    exact .inr ⟨_,_,⟨y,ey,rfl,v,sy⟩,⟨z,ez,rfl,v,sz⟩,sum⟩
  have hy : hub Y f g y = 0 := by_contra fun ne ↦ sy (Spokes.single vis ey hv.2 ny ne)
  have hz : hub Y f g z = 0 := by_contra fun ne ↦
    sy ⟨hv.2,same.trans (Spokes.single vis ez hv.2 nz ne).2⟩
  exact .inl (by rw [sum,hy,hz,add_zero])

end GroupOptimization.GeneralDeltaIP.Clique
