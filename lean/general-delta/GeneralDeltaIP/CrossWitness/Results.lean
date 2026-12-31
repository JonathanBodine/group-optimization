import GeneralDeltaChallenges.Regions
import GeneralDeltaIP.SupportPacking.Results

/-!
# A crossing circuit uses a boundary coordinate

If every boundary coordinate vanished, separation would put the restriction
to the region in the kernel. A crossing makes that restriction nonzero
with strictly smaller support, contradicting circuit minimality.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Finset Gain

theorem active_eq {N n : ℕ} {π : Fin N → Fin n} {x : Fin N → ℤ} {y : Fin n → ℝ}
    (proj : y ∘ π = realGain x) : active π y = used x := by
  ext i
  have hi : y (π i) = (x i : ℝ) := congrFun proj i
  simp [active, used, hi]

theorem crossWitness : CrossWitness := by
  intro N h n e T E π F B J sep x y hx hy proj cross
  rw [active_eq proj] at cross
  by_contra! vanish
  let z : Fin N → ℝ := fun i ↦ if i ∈ B then y (π i) else 0
  have coord (i) : y (π i) = (x i : ℝ) := congrFun proj i
  have pos (i) : 0 ≤ z i := by
    apply ite_nonneg _ le_rfl
    rcases hx.1.2.1 i with h | h <;> simp [coord, h]
  have nz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := cross.1
    obtain ⟨used_i, inside⟩ := mem_inter.mp hi
    intro eq
    exact (mem_filter.mp used_i).2 (by simpa [z, inside, coord] using congrFun eq i)
  have sub (i) (hi : x i = 0) : z i = 0 := by simp [z, coord, hi]
  have back := hx.2 z pos nz (sep y hy vanish) sub
  apply cross.2
  intro i hi
  by_contra outside
  exact (mem_filter.mp hi).2 (back i (by simp [z, outside]))

end GroupOptimization.GeneralDeltaIP.Packing
