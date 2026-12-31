import GeneralDeltaChallenges.WiringChecks

/-! # Testing an arbitrary pair of sites by bringing them next to each other -/

namespace GroupOptimization.GeneralDeltaIP.Wiring

theorem localCheck : LocalCheck := by
  classical
  intro n k U _ move S q small localQ allow i hi j hj
  by_cases eq : i = j
  · subst j
    simpa using allow
  have room : 1 < n := by omega
  let left : Fin n := ⟨0,by omega⟩
  let right : Fin n := ⟨1,room⟩
  let first := Equiv.swap i left
  have first_i : first i = left := Equiv.swap_apply_left _ _
  have away : left ≠ first j := first_i ▸ first.injective.ne eq
  have loc : left ≠ right := by simp [left,right]
  let perm := first.trans (Equiv.swap (first j) right)
  have at_i : perm i = left := by
    rw [show perm i = Equiv.swap (first j) right (first i) from rfl, first_i]
    exact Equiv.swap_apply_of_ne_of_ne away loc
  have at_j : perm j = right := Equiv.swap_apply_left _ _
  let src : S → Fin n := Subtype.val
  let dst := perm ∘ src
  have count : Fintype.card S ≤ k := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have inj : Function.Injective dst := perm.injective.comp Subtype.val_injective
  have unpack := move count dst src inj Subtype.val_injective
  have pack := move count src dst Subtype.val_injective inj
  have shifted : U.allows (fun a b ↦ q (a ∘ perm) b) := by
    apply U.pull unpack allow
    intro a b c run
    exact localQ _ _ _ fun t ht ↦ run ⟨t,ht⟩
  apply U.pull pack (U.guard shifted left right rfl)
  intro a b c run
  have read (t) (ht : t ∈ S) : b (perm t) = a t := run ⟨t,ht⟩
  refine and_congr ?_ (localQ _ _ _ read)
  rw [← at_i, ← at_j, read i hi, read j hj]

end GroupOptimization.GeneralDeltaIP.Wiring
