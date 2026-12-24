import TrimodularIP.Adaptive.TokenCode

/-!
# Division of a unary index by a positive radix

The greatest index whose product fits is the quotient. The scan is
bounded by the dividend itself, including when the radix is one.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby

open GroupSFM GroupSFM.Machine
open scoped Classical

theorem divideCode {Ω : Type} {E : Env Ω} {a m : Ω → ℕ}
    (ha : SP E (fun i ↦ .idx (a i))) (hm : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .pair (.idx (a i / (m i + 1))) (.idx (a i % (m i + 1)))) := by
  let R := fun i (j : Fin (a i + 1)) ↦ j.val * (m i + 1) ≤ a i
  have hex (i) : ∃ j, R i j := ⟨0, by simp [R]⟩
  have hd := hm.add (Run.one E)
  have hp := (ha.add (Run.one E)).selectIndex (R := R) hex fun _ l hj ↦
    (hj.mul (hd.pull l)).le (ha.pull l)
  have hq : SP E (fun i ↦ .idx (a i / (m i + 1))) := by
    refine hp.congr fun i ↦ congrArg Value.idx ?_
    apply le_antisymm
    · exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (pick_spec (hex i))
    let j : Fin (a i + 1) := ⟨_, Nat.lt_succ_of_le (Nat.div_le_self (a i) (m i + 1))⟩
    exact show j.val ≤ (pick (hex i)).val from le_pick (hex i)
      (show R i j from Nat.div_mul_le_self _ _)
  exact hq.both ((ha.sub (hd.mul hq)).congr fun _ ↦
    congrArg Value.idx Nat.mod_eq_sub_mul_div.symm)

end GroupOptimization.TrimodularIP.Nearby
