import GeneralDeltaChallenges.TerminalProduct
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Cost.Basic

/-! # Packing budgets of reported products

At height h a leaf may use any budget up to 2^h times the original
bound. At a join the two child budgets add to this exact amount.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Binary DisplayTree Shore

private theorem leafBudget {q n : ℕ} (h : ℕ) {L : Rational n} {y}
    (data : leaf (reported q) n L y) : Witness (2^h*q) n L y := by
  rcases data with ⟨zero,rfl⟩ | ⟨_,⟨p,F,z,ok,eq,_,rfl⟩,rfl⟩
  · exact .empty zero
  have bound : q ≤ 2^h*q := Nat.le_mul_of_pos_left _ (by positivity)
  have larger : F.Valid (2^h*q) :=
    { ok with bound := fun V disj bad ↦ (ok.bound V disj bad).trans bound }
  have rev : polar p F.space = L := by
    rw [← eq]
    cases p <;> simp [polar]
  rw [← rev]
  exact .single p F z larger

theorem totalBudget : TotalBudget := by
  intro q h
  induction h with
  | zero => exact fun _ _ _ data ↦ leafBudget 0 data
  | succ h ih =>
    intro n L y data
    rcases data with l | ⟨X,U,V,u,v,rfl,left,right,rfl⟩
    · exact leafBudget (h+1) l
    rw [pow_succ,mul_two,add_mul]
    exact .join X (ih _ U u left) (ih _ V v right)

theorem finish : Finish := by
  rintro t h n L y ⟨R,data,dist,cap,powers⟩
  have size : 2^h * qBound t ≤ limit t h := le_max_right _ _
  exact ⟨R,(distance_le_codimSum L R).trans (dist.trans (le_max_left _ _)),
    cap.trans (Nat.pow_le_pow_right (by decide) size),powers,
    _,size,totalBudget _ _ _ _ _ data⟩

end GroupOptimization.GeneralDeltaIP.Terminals
