import TrimodularIP.Positive.Cover
import TrimodularIP.Positive.ClassifiedRays

/-!
# Choosing a good group from the surviving list
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {r : τ → Fin n → ℤ} {B : Finset τ} {b : ι ⊕ κ → ℤ}

theorem sixth (B : Finset τ) (color : τ → Fin 6) :
    ∃ C ⊆ B, (B.card:ℝ) ≤ 6 * C.card ∧ ∃ a, ∀ i ∈ C, color i = a := by
  obtain ⟨a,_,ha⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := B) (t := univ) (f := color) (b := (B.card : ℝ) / 6)
    (fun _ _ ↦ mem_univ _) univ_nonempty (by simp; linarith)
  exact ⟨_, filter_subset _ _, by linarith, a, fun _ hi ↦ (mem_filter.mp hi).2⟩

theorem SiteFacts.group (hs : SiteFacts) (hc : Local D F γ j (used D r B) I)
    (hb : Certificate D F j v (used D r B) b)
    (f : τ → ι) (hf : ∀ i ∈ B, f i ∈ I)
    (hl : ∀ i ∈ B, Lift D (used D r B) I (f i) (r i)) :
    ∃ C ⊆ B, (B.card:ℝ) ≤ 6 * C.card ∧
      ∀ q, PositionRay D q → On D (used D r C) (realVec q) →
        gain F j (realVec q) = 0 ∨ gain F j (realVec q) = 1 := by
  have hn : NoTwo D (used D r B) I := by
    intro q hq ho
    rw [← hc.eq _ ho]
    exact hb.no_two_by_cases hc.rows hq ho
  by_cases h : ∃ q, PositionRay D q ∧ On D (used D r B) (realVec q) ∧ gain F j (realVec q) = 3
  · obtain ⟨q,hq,ho,hh⟩ := h
    obtain ⟨m,hm⟩ := hb.triple_by_cases hc.rows hq ho hh
    obtain ⟨U,hu,hcover⟩ := hs.cover hc hn hm hq ho hh
    have hcolor (i : τ) : ∃ a, i ∈ B → f i ∈ U a := by
      by_cases hi : i ∈ B
      · obtain ⟨a,ha⟩ := hcover (f i) (hf i hi)
        exact ⟨a,fun _ ↦ ha⟩
      exact ⟨0,fun e ↦ (hi e).elim⟩
    choose color hcolor using hcolor
    obtain ⟨C,hC,hsz,a,ha⟩ := sixth B color
    refine ⟨C,hC,hsz,fun x hx hy ↦ ?_⟩
    have hw := hy.mono (used_mono hC)
    apply hc.good hn hx hw
    apply (hu a).no_three hc hx hw
    intro i hi hi'
    apply hy.off
    rintro ⟨k,hk,hne⟩
    have he := (hl k (hC hk)).2.2 i hi
    have hfi := hcolor k (hC hk)
    rw [ha k hk] at hfi
    have hne' : i ≠ f k := by rintro rfl; exact hi' hfi
    exact hne (he.trans (ite_eq_right hne'))
  refine ⟨B,Subset.rfl,by linarith [Nat.cast_nonneg (α := ℝ) B.card],?_⟩
  exact fun q hq ho ↦ hc.good hn hq ho (fun hh ↦ h ⟨q,hq,ho,hh⟩)

omit [Fintype κ] in
theorem sumAt_one (hm : MassRows D F γ) (hq : PositionRay D q)
    (he : sumAt D J (realVec q) = 1) :
    ∃ i : J, ∀ k ∈ J, (realMat D *ᵥ realVec q) k = if k = i.val then 1 else 0 := by
  have hn : ∃ i ∈ J, (realMat D *ᵥ realVec q) i ≠ 0 := by
    by_contra! h
    have h0 : sumAt D J (realVec q) = 0 := sum_eq_zero h
    linarith
  obtain ⟨i,hi,hi'⟩ := hn
  have h₁ : (realMat D *ᵥ realVec q) i = 1 := by
    rw [← realVec_mulVec] at hi' ⊢
    rcases hq.binary hm.tu i with e|e <;> simp_all only [realVec_apply,Int.cast_zero,
      Int.cast_one,ne_eq,not_true_eq_false]
  refine ⟨⟨i,hi⟩,fun k hk ↦ ?_⟩
  change (realMat D *ᵥ realVec q) k = if k = i then 1 else 0
  by_cases e : k = i
  · simp [e,h₁]
  rw [ite_eq_right e]
  have hzero : ∑ a ∈ J.erase i, (realMat D *ᵥ realVec q) a = 0 := by
    unfold sumAt at he
    rw [← add_sum_erase _ _ hi,h₁] at he
    linarith
  exact (sum_eq_zero_iff_of_nonneg (fun a _ ↦ hq.nonneg a)).mp hzero k
    (mem_erase.mpr ⟨e,hk⟩)

end GroupOptimization.TrimodularIP.Positive
