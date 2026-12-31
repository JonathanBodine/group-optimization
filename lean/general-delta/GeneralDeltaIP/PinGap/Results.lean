import GeneralDeltaIP.PinGap.Share
import GeneralDeltaIP.PinGrowth.Results

/-! # Either a bounded pin set suffices or short prices open a gap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

open Market

theorem pinOrGap : PinOrGap := by
  intro b hb
  obtain ⟨r,hr,big⟩ := scales b hb
  let K := 4*b*r
  refine ⟨K,?_⟩
  intro V _ _ M W h
  by_contra! both
  obtain ⟨none,nogap⟩ := both
  choose P opt using fun j ↦ minimal_exists M j
  let v := fun j ↦ M.left (P j)
  have step (j : ℕ) (le : j+b ≤ K) : 3*v (j+b) ≤ 2*v j := by
    have size := (opt j).1.1
    obtain ⟨Q,small,low⟩ := reduce h none nogap (P := P j) (by omega)
    have l := (opt (j+b)).1.2 Q (by omega)
    unfold v
    omega
  have strict := grow (b := b) (r := r) (v := v) step (pinned_pos h none (opt K).1.1) big
  obtain ⟨D,f,hits,limit⟩ := share h none nogap (opt K)
  obtain ⟨Q,few,low⟩ := replace h (P K) f
  have size : Q.card ≤ 3*b*r := by
    have split : (P K \ D).card + (D ∩ P K).card = (P K).card := by
      rw [inter_comm, card_sdiff_add_card_inter]
    have bound := (opt K).1.1
    have eq : 3*b*r = 3*(b*r) := Nat.mul_assoc ..
    have eq' : K = 4*(b*r) := Nat.mul_assoc ..
    have br : b*5 ≤ b*r := Nat.mul_le_mul_left b hr
    omega
  apply strict.not_ge
  calc
    v (3*b*r) ≤ M.left Q := (opt _).1.2 Q size
    _ ≤ M.left (P K \ D) - M.gain D := le_sub_iff_add_le.mpr low
    _ ≤ (↑K + 1) * v K := limit
    _ = _ := by simp [K]

end GroupOptimization.GeneralDeltaIP.Stable
