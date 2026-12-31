import GeneralDeltaChallenges.CliqueGains
import GeneralDeltaIP.CliqueComponents.Results
import GeneralDeltaIP.CliqueTogether.Results

/-! # Six nonzero elementary traces in rank three -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Module Block

/-- Project along the difference of the two targets. The common trace
remains nonzero and its fiber consists of just the two targets. -/
theorem sixImages : SixImages := by
  intro E M _ _ A S comp f dim y hy ny z hz nz ne
  let U := (center A Sᶜ).map f
  let d := z - y
  have hd : d ∈ U := U.sub_mem hz hy
  have nonzero : d ≠ 0 := sub_ne_zero.mpr ne.symm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nonzero
  have one : d i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi
  let g : Bits M →ₗ[ZMod 2] Bits M := LinearMap.id - (LinearMap.proj i).smulRight d
  have fiber (v : Bits M) (same : g v = g y) : v = y ∨ v = z := by
    have zero : g (v - y) = 0 := by rw [map_sub,same,sub_self]
    have eq : v - y = (v - y) i • d := sub_eq_zero.mp zero
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) ((v - y) i) with bit|bit
    · rw [bit,zero_smul] at eq
      exact .inl (sub_eq_zero.mp eq)
    rw [bit,one_smul] at eq
    exact .inr (sub_left_inj.mp (show v - y = z - y from eq))
  have live : g y ≠ 0 := by
    intro dead
    exact (fiber 0 ((map_zero g).trans dead.symm)).elim ny.symm nz.symm
  have low : finrank (ZMod 2) ((center A Sᶜ).map (g.comp f)) ≤ 2 := by
    have sub : (center A Sᶜ).map (g.comp f) ≤ U := by
      rintro _ ⟨x,hx,rfl⟩
      exact U.sub_mem (show f x ∈ U from ⟨x,hx,rfl⟩) (U.smul_mem (f x i) hd)
    by_contra! high
    change finrank (ZMod 2) U ≤ 3 at dim
    have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
    obtain ⟨x,_,same⟩ := eq.ge hd
    have vanish : (g (f x)) i = 0 := by
      change f x i - (f x i) • d i = 0
      simp [one]
    exact hi ((congrFun same i).symm.trans vanish)
  have mem : g y ∈ (center A Sᶜ).map (g.comp f) := by
    obtain ⟨x,hx,eq⟩ := hy
    exact ⟨x,hx,congrArg g eq⟩
  obtain ⟨x,elem,same⟩ := exactTrace_of_together together A S comp (g.comp f) low (g y) mem live
  exact ⟨x,elem,fiber (f x) same⟩

end GroupOptimization.GeneralDeltaIP.Clique
