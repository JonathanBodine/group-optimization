import TrimodularIP.Algorithm.OuterProbe
import TrimodularIP.Algorithm.OddPrices

/-!
# The transfer and all cases of the outer separation query (Lemma 3.5)
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Margin
open scoped Classical

variable {ι : Type} [Fintype ι] {n T : ℕ} {X : UnitBox ι n} {x v : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w H ℓ r : Fin n → ℤ} {p t : ℤ} {b : X.Tight v → ℝ}

theorem transfer (hf : Full X.Q) (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (h : X.Coordinates v B D w 2) (ht : ChartTest B v w 2 H) (hv : X.Feasible v)
    (hb : X.OptimalPrices v ℓ b) (hgap : 0 ≤ gap ℓ t v)
    (hr : PositionRay D r) (hy : (X.vertexLabel v D w H 2).Feasible r)
    (hfail : ¬X.Feasible (pointAt B v (realVec r)))
    (hlarge : ¬ (0 < b ⬝ᵥ realVec (D *ᵥ r) ∧ gap ℓ t v ≤ 2 * (b ⬝ᵥ realVec (D *ᵥ r))))
    {a : ι → ℚ} {z : Fin n → ℚ} (hz : toReal z = x)
    (hx : X.LPQuery ℓ t x) (ha : X.slack x = toReal a) : X.CanReply ℓ t T a := by
  let δ := b ⬝ᵥ realVec (D *ᵥ r)
  have hd : 0 ≤ δ := dotProduct_nonneg_of_nonneg hb.lower (by rw [realVec_mulVec]; exact hr.nonneg)
  have hg : GapOK (gap ℓ t v) δ := by
    refine ⟨hgap,?_⟩
    rcases hd.eq_or_lt with he|he
    · exact .inl he.symm
    · exact .inr (lt_of_not_ge (fun hu ↦ hlarge ⟨he,hu⟩))
  have hv' := h.third_vertex ht hv hr hy hfail
  obtain ⟨i,_⟩ := h.shift_thirds hr
  obtain ⟨⟨f,hf'⟩,hc⟩ := coordinatesAtFractionalVertex _ _ hm hv' (not_integral_of_loose i)
  obtain ⟨E,w',p',h'⟩ := hc f hf'
  have he := h.shift_denominator hr h'
  subst p'
  exact reply_three hf hm h' hv'.1 ⟨i⟩ hb hg hd (h.lost_shift hr b).le hz hx ha

theorem reply_two (hf : Full X.Q) (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (h : X.Coordinates v B D w 2) (hv : X.Feasible v) (hl : Nonempty (X.Loose v))
    (hb : X.OptimalPrices v ℓ b) (hgap : 0 ≤ gap ℓ t v)
    {a : ι → ℚ} {z : Fin n → ℚ} (hz : toReal z = x)
    (hx : X.LPQuery ℓ t x) (ha : X.slack x = toReal a) : X.CanReply ℓ t T a := by
  obtain ⟨i⟩ := hl
  obtain ⟨H,_,ht,hc⟩ := h.looseTest i 1 (by simp)
  obtain ⟨o,ho⟩ := (X.vertexLabel v D w H 2).answer_exists h.identity b
  by_cases hg : UnderGap D b ℓ t o
  · cases o with
    | none => exact False.elim hg
    | some y =>
      have hr := odd_minimum_ray h ht hb.lower ho
      by_cases hy : X.Feasible (pointAt B v (realVec y))
      · exact ⟨.inl true,trial_yes (qualified_of_label hb h ht ho.1 hg hy)⟩
      by_cases hs : 0 < b ⬝ᵥ realVec (D *ᵥ y) ∧ gap ℓ t v ≤ 2 * (b ⬝ᵥ realVec (D *ᵥ y))
      · obtain ⟨ans,ok⟩ := small_gap hf hm hv h ht hc hb ho hs.1 hs.2 hx.1 hx.2
        exact reply_of_answer ha ok
      exact transfer hf hm h ht hv hb hgap hr ho.1 hy hs hz hx ha
  · refine ⟨.inl false,trial_no ?_⟩
    rintro ⟨y,hy⟩
    exact hg (underGap_of_qualified hv hb h ht ho hy)

theorem outer_reply (hf : Full X.Q) (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (h : X.Coordinates v B D w p) (hv : X.Feasible v) (hl : Nonempty (X.Loose v))
    (hb : X.OptimalPrices v ℓ b) (hgap : 0 ≤ gap ℓ t v)
    {a : ι → ℚ} {z : Fin n → ℚ} (hz : toReal z = x)
    (hx : X.LPQuery ℓ t x) (ha : X.slack x = toReal a) : X.CanReply ℓ t T a := by
  rcases h.prime with rfl|rfl
  · exact reply_two hf hm h hv hl hb hgap hz hx ha
  · exact reply_three hf hm h hv hl hb ⟨hgap,.inl rfl⟩ le_rfl (X.lost_self v b).le hz hx ha

end GroupOptimization.TrimodularIP.UnitBox
