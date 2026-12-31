import GeneralDeltaChallenges.PruneActive
import GeneralDeltaIP.Triangular.Pairing
import GeneralDeltaIP.Pair.Restrict

/-! # Representing the half-cycle pairing on a vanishing shore -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Binary Relations Triangular Matrix

theorem halfCosts : HalfCosts := by
  classical
  intro E _ r A t S zero
  let P := Pair.onSet (dual (rowSpace A)) S
  have apart (y : P) : Apart y.val (cocycle A t) :=
    fun _ nz ↦ zero ((Pair.mem_onSet.mp y.property).2 nz)
  let q : P →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun y ↦ pairing A y.val t
    map_add' := fun x y ↦ pairing_add_left (Pair.mem_onSet.mp x.property).1
      (Pair.mem_onSet.mp y.property).1 (apart x) (apart y)
    map_smul' := by
      intro a y
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl|rfl
      · simp [pairing,halfCycle]
      simp }
  obtain ⟨g,extn⟩ := q.exists_extend
  refine ⟨fun e ↦ g (Pi.single e 1),?_⟩
  intro y hy sub
  have value : g y = pairing A y t :=
    DFunLike.congr_fun extn (⟨y,Pair.mem_onSet.mpr ⟨hy,sub⟩⟩ : P)
  have expand : (∑ e, y e • (Pi.single e 1 : Bits E)) = y := by
    funext i
    rw [Finset.sum_apply,Fintype.sum_eq_single i]
    · simp
    intro j ne
    rw [Pi.smul_apply,Pi.single_eq_of_ne ne.symm,smul_zero]
  rw [← value,← expand] -- Expand the linear form on the coordinate basis.
  rw [map_sum,expand]
  simp only [map_smul,smul_eq_mul,dotProduct]

end GroupOptimization.GeneralDeltaIP.Prune
