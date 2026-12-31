import GeneralDeltaIP.Components.Relabel

/-!
# Paying for connected summands with fully disjoint pairs

Retain an arbitrary right summand throughout induction. Peeling off
one nonregular connected summand strictly decreases the fully disjoint
length even in the presence of this remainder. This avoids assuming
that a minimum over lifts is additive.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module Replication Triangular
open scoped Classical

variable {ι κ η : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {V : Submodule (ZMod 2) (κ → ZMod 2)} {W : Submodule (ZMod 2) (η → ZMod 2)}
    {a : ℕ}

variable [Fintype ι] [Fintype κ]

theorem sigma_inr (U : Submodule (ZMod 2) (ι → ZMod 2))
    (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    sigma V ≤ sigma (directSum U V) := by
  simpa only [copies_inr] using sigma_copies_le (directSum U V) (Sum.inr : κ → ι ⊕ κ)

theorem sigma_reassociate [Fintype η] {α : Type} [Fintype α]
    {X : Submodule (ZMod 2) (α → ZMod 2)} (e : κ ⊕ η ≃ ι)
    (h : copies U e = directSum V W) :
    sigma (directSum V (directSum W X)) ≤ sigma (directSum U X) := by
  have hr := sigma_copies_le (directSum U X) (Sum.map e (id : α → α))
  rw [copies_directSum, h, copies_id] at hr
  exact (copies_sumAssoc V W X ▸
    (sigma_copies_le (directSum (directSum V W) X) (Equiv.sumAssoc κ η α).symm)).trans hr

theorem distance_with_remainder (h : ComponentTest U a)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    regularDistance U + a * sigma V ≤ a * sigma (directSum U V) := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι κ with
  | ind n ih =>
    by_cases c : Connected U
    · by_cases hu : Regular U
      · rw [hu.zero, zero_add]
        exact Nat.mul_le_mul_left _ (sigma_inr U V)
      calc
        _ ≤ a + a * sigma V := Nat.add_le_add_right (h U (.refl U) c hu) _
        _ = a * (sigma V + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (sigma_lt_directSum hu V)
    unfold Connected at c
    push Not at c
    obtain ⟨S,⟨x,hx⟩,⟨y,hy⟩,hc⟩ := c
    have hS : cutOrder U S = 0 := by omega
    have hT : cutOrder U Sᶜ = 0 := by rw [cutOrder_compl, hS]
    have left : Fintype.card S < n := hn ▸ Fintype.card_subtype_lt (x := y) hy
    have right : Fintype.card ↥(Sᶜ) < n := hn ▸
      Fintype.card_subtype_lt (x := x) (show x ∉ Sᶜ by simpa)
    have h₁ := ih _ left (h.summand (summand_project S hS))
      (directSum (project U Sᶜ) V) rfl
    have h₂ := ih _ right (h.summand (summand_project Sᶜ hT)) V rfl
    have hs := split_of_order_zero S hS
    have hd : regularDistance U ≤ regularDistance (project U S) +
        regularDistance (project U Sᶜ) := by
      rw [← regularDistance_copies (Equiv.Set.sumCompl S).surjective, hs]
      exact regularDistance_directSum_le _ _
    have h₃ := Nat.mul_le_mul_left a (sigma_reassociate (X := V) _ hs)
    omega

theorem componentBound : ComponentBound := by
  intro ι _ U a h
  have h₀ := distance_with_remainder h (⊤ : Submodule (ZMod 2) (Empty → ZMod 2))
  have h₁ := sigma_copies_le U (Equiv.sumEmpty ι Empty)
  rw [copies_sumEmpty] at h₁
  exact (Nat.le_add_right _ _).trans (h₀.trans (Nat.mul_le_mul_left _ h₁))

theorem componentTestThree : ComponentTestThree := by
  intro ι _ L hL a
  refine ⟨componentTest_of_le, fun h ↦ (componentBound _ _ h).trans ?_⟩
  have hs := (sigma_le_tau _).trans (tau_modTwo_le_log hL)
  exact (Nat.mul_le_mul_left a (hs.trans (by decide : Nat.log 2 3 ≤ 1))).trans_eq
    (Nat.mul_one _)

end GroupOptimization.GeneralDeltaIP.Binary
