import TrimodularIP.Algorithm.Slabs
import TrimodularChallenges.Threshold

/-!
# The outer fixed-margin replies in Lemma 3.5

The acceptance predicate distinguishes unconditional negative answers
from trial-dependent positive answers. The cut case always uses the
actual set of qualifying integer points.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Margin
open scoped Classical

variable {ι : Type} [Fintype ι] {n T : ℕ} {X : UnitBox ι n} {x u v : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w ℓ γ : Fin n → ℤ} {t : ℤ} {b : X.Tight u → ℝ} {δ : ℝ}

omit [Fintype ι] in
theorem trial_no (hn : ¬ ∃ x, X.Qualifies ℓ t x) : X.TrialAnswer ℓ t T false :=
  ⟨fun he ↦ (hn he).elim,fun _ _ _ he ↦ by cases he⟩

omit [Fintype ι] in
theorem trial_yes (he : ∃ x, X.Qualifies ℓ t x) : X.TrialAnswer ℓ t T true :=
  ⟨fun _ ↦ rfl,fun _ _ _ _ ↦ he⟩

def CanReply (X : UnitBox ι n) (ℓ : Fin n → ℤ) (t : ℤ) (T : ℕ) (a : ι → ℚ) :=
  ∃ r, Sound (X.hidden ℓ t) (X.TrialAnswer ℓ t T) a r

theorem reply_of_cut {a : ι → ℚ} (ha : X.slack x = toReal a) {α : ι → ℤ}
    (hc : X.MarginOne x ℓ t α) : X.CanReply ℓ t T a := by
  refine ⟨.inr (fun i ↦ (α i : ℚ)),?_,?_⟩
  · intro i
    rcases hc.1 i with h|h|h <;> norm_num [h]
  · rintro _ ⟨y,hy,rfl⟩
    have he : toReal (fun i ↦ (α i : ℚ)) = realVec α := funext fun _ ↦ Rat.cast_intCast _
    rw [he,← ha]
    exact le_trans (by norm_num) (hc.2 y hy)

theorem reply_of_answer {a : ι → ℚ} (ha : X.slack x = toReal a)
    {o} (ho : X.PointOrCut x ℓ t o) : X.CanReply ℓ t T a := by
  cases o with
  | inl y => exact ⟨.inl true,trial_yes ⟨y,ho⟩⟩
  | inr c => exact reply_of_cut ha ho

theorem trial_tight (X : UnitBox ι n) (v : Fin n → ℝ) {R T : ℕ}
    (h : R ≤ T ∨ Nat.card ι ≤ T) : R ≤ T ∨ Nat.card (X.Tight v) ≤ T :=
  h.imp_right fun ht ↦ (Nat.card_le_card_of_injective
    (Subtype.val : X.Tight v → ι) Subtype.val_injective).trans ht

theorem reply_of_inner {a : ι → ℚ} (ha : X.slack x = toReal a)
    {o} (ho : X.InnerAnswer x ℓ t D γ (coordinatesOf B v x) T o) :
    X.CanReply ℓ t T a := by
  cases o with
  | some r => exact reply_of_answer ha ho
  | none => exact ⟨.inl true,fun _ ↦ rfl,fun R hR hRT _ ↦ ho.2 R hR (X.trial_tight v hRT)⟩

/-- The denominator-three branch, including a possible transfer from
the original LP optimum u. -/
theorem reply_three (hf : Full X.Q)
    (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (h : X.Coordinates v B D w 3) (hv : X.Feasible v) (hl : Nonempty (X.Loose v))
    (hb : X.OptimalPrices u ℓ b) (hg : GapOK (gap ℓ t u) δ)
    (hd : 0 ≤ δ) (hlost : X.lostMass u v b ≤ δ)
    {a : ι → ℚ} {z : Fin n → ℚ} (hz : toReal z = x)
    (hx : X.LPQuery ℓ t x) (ha : X.slack x = toReal a) : X.CanReply ℓ t T a := by
  obtain ⟨_,γ,hγ,he⟩ := h.thirds rfl hl
  have ht := h.test_of_thirds he
  have hy (y : Fin n → ℤ) (hq : InQ3 D (X.slabs v B) (realVec y)) (hr : TargetResidue γ y)
      (hc : X.lossForm u v B D b (gap ℓ t u) δ (realVec y) ≤ 1) : ∃ x, X.Qualifies ℓ t x := by
    obtain ⟨z,_,hz⟩ := hb.cheap_target h hv hg hd hlost he hq hr hc
    exact ⟨z,hz⟩
  obtain ⟨o,ho⟩ := innerPriceSearch hf hm h ht hx.1 hz hγ (h.in_slab hx.1)
    (h.loss_price hb.lower hg) (hb.loss_bound h hv hg hx.1 hx.2) hy T
  exact reply_of_inner ha ho

end GroupOptimization.TrimodularIP.UnitBox
