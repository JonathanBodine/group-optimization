import GeneralDeltaChallenges.AnchorsBase
import GeneralDeltaIP.SignalEndRules.Results
import GeneralDeltaIP.SignalSquare.Results

/-! # A basis of endpoint readings -/

namespace GroupOptimization.GeneralDeltaIP.Anchors

open Relations Border Signal

theorem basis : Anchors.Basis := by
  intro n S T _ P
  obtain ⟨add, through, _, _⟩ := endRules P
  have zero : ends P 0 0 = 0 := by
    have eq := add 0 0 0 0
    simp only [add_zero] at eq
    exact add_left_cancel (eq.symm.trans (add_zero _).symm)
  let f : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (Label n) :=
    { toFun := fun x ↦ ends P x 0
      map_add' := fun x y ↦ by simpa using add x y 0 0
      map_smul' := by
        intro a x
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;> simp [zero] }
  let rows := fun i ↦ f (Pi.single i 1)
  have eval (x : Bits (Fin (n+1))) : evaluate rows x = f x := by
    have sum : (∑ i, x i • (Pi.single i 1 : Bits (Fin (n+1)))) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv => rhs; rw [← sum, map_sum]
    funext j
    simp [evaluate, rows, Finset.sum_apply]
  have det : detects rows := by
    intro x eq
    rw [eval] at eq
    change ends P x 0 = 0 at eq
    funext i
    rw [← through x 0 i, eq]
    simp
  obtain ⟨r, _, full⟩ := extractSquare rows det
  let H := (Replication.read (ZMod 2) r).comp f
  have inj : Function.Injective H := by
    intro x y eq
    apply sub_eq_zero.mp
    apply full
    have vanish : H (x-y) = 0 := by rw [map_sub, eq, sub_self]
    funext i
    change evaluate rows (x-y) (r i) = 0
    rw [eval]
    exact congrFun vanish i
  refine ⟨r, LinearEquiv.ofBijective H (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro x z i
  have eq := add x 0 0 z
  rw [add_zero, zero_add] at eq
  exact congrFun eq (r i)

end GroupOptimization.GeneralDeltaIP.Anchors
