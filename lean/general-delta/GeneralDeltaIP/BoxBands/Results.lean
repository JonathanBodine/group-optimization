import GeneralDeltaChallenges.BoxSelect

/-! # Separated bands from a rectangular sample of jumps -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

variable {p k : ℕ}

private def bands (d : ℕ) (r : Fin (p+1) ↪o Fin (k+1)) : Bands (size d k) p where
  lo i := tileStart 0 d (r i.castSucc)
  hi i := tileStart 0 d (r i.castSucc) + d
  order _ := Nat.le_add_right _ _
  valid i := (tile (full (size d k)) (r i.castSucc,0)).fitRow
  apart i j lt := by
    have step : (r i.castSucc).val < (r j.castSucc).val :=
      r.strictMono (show i.castSucc < j.castSucc from lt)
    have sep := Nat.mul_le_mul_right (d+1) step
    rw [Nat.succ_mul] at sep
    unfold tileStart
    omega

theorem bandsOfJumps : BandsOfJumps := by
  intro E d k p a z t r c sample
  have interior : 0 < t.val ∧ t.val < d := by
    obtain ⟨v,w,_,_,hv,hw,_,_,before,after⟩ := sample 0 0
    omega
  let R := bands d r
  let C := bands d c
  let h : Fin p → Fin (size d k + 1) := fun i ↦
    ⟨R.lo i + t.val,by
      have bound : R.lo i + d ≤ size d k := R.valid i
      omega⟩
  refine ⟨R,C,h,?_,fun i j ↦ sample i.castSucc j.castSucc⟩
  intro i
  change R.lo i < R.lo i + t.val ∧ R.lo i + t.val < R.lo i + d
  omega

end GroupOptimization.GeneralDeltaIP.BoxGrid
