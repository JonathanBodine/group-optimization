import GeneralDeltaChallenges.CliqueGains
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Binary.Metric

/-! # Recording the missing equations in the dual

Use coordinates on the image of the larger dual in the quotient by
the smaller dual. Extend the coordinate map to the ambient quotient
and pad unused positions by zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Module Binary Relations Function

private theorem coordinates (P : Type) [AddCommGroup P] [Module (ZMod 2) P]
    [FiniteDimensional (ZMod 2) P] {k : ℕ} (small : finrank (ZMod 2) P ≤ k) :
    ∃ q : P →ₗ[ZMod 2] Bits (Fin k), Injective q := by
  let m := finrank (ZMod 2) P
  let e : P ≃ₗ[ZMod 2] Bits (Fin m) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi,Fintype.card_fin])
  let q : P →ₗ[ZMod 2] Bits (Fin k) :=
    LinearMap.pi fun i ↦ if h : i.val < m then
      (LinearMap.proj (⟨i.val,h⟩ : Fin m)).comp e.toLinearMap else 0
  refine ⟨q,fun x y eq ↦ e.injective ?_⟩
  funext i
  have atIndex := congrFun eq (Fin.castLE small i)
  simpa [q,i.isLt] using atIndex

theorem gainSplit : GainSplit := by
  intro E _ U W k sub dist
  have incl : dual U ≤ dual W := dual_antitone sub
  let P := (dual W).map (dual U).mkQ
  have small : finrank (ZMod 2) P ≤ k := by
    have dim := finrank_map_add_finrank_inf_ker (dual W) (dual U).mkQ
    rw [Submodule.ker_mkQ,inf_eq_right.mpr incl] at dim
    rw [← distance_dual,distance,inf_eq_left.mpr incl] at dist
    unfold P
    omega
  obtain ⟨q,inj⟩ := coordinates P small
  obtain ⟨g,extn⟩ := q.exists_extend
  refine ⟨g.comp (dual U).mkQ,le_antisymm (le_inf incl ?_) ?_⟩
  · intro x hx
    have zero : (dual U).mkQ x = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact hx
    rw [LinearMap.mem_ker,LinearMap.comp_apply,zero,map_zero]
  rintro x ⟨hx,hg⟩
  let y : P := ⟨(dual U).mkQ x,⟨x,hx,rfl⟩⟩
  have value : g ((dual U).mkQ x) = q y := DFunLike.congr_fun extn y
  change g ((dual U).mkQ x) = 0 at hg
  rw [value,map_eq_zero_iff _ inj] at hg
  have zero : (dual U).mkQ x = 0 := Subtype.ext_iff.mp hg
  rwa [← LinearMap.mem_ker,Submodule.ker_mkQ] at zero

end GroupOptimization.GeneralDeltaIP.Clique
