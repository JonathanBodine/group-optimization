import TrimodularIP.Linkage.Generic

/-! # Ordered tie parameters on a segment of costs (§6.1) -/

noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Sites Sites.Projection Finset
open scoped Classical

variable {n k : ℕ} {a b : Form n} {W : Finset (Fin n → ℝ)}
  {f : Fin (k+1) → ℝ}

/-- The interior entries of this subdivision are exactly the tie parameters.
Several vectors may give the same parameter. -/
structure CostIntervals (a b : Form n) (W : Finset (Fin n → ℝ))
    {k : ℕ} (f : Fin (k+1) → ℝ) : Prop where
  strict : StrictMono f
  start : f 0 = 0
  finish : f (Fin.last k) = 1
  endpoints : ∀ x ∈ W, a x ≠ 0 ∧ b x ≠ 0
  tie : ∀ i, 0 < i → i < Fin.last k →
    ∃ x ∈ W, (1 - f i) * a x + f i * b x = 0
  avoids : ∀ i : Fin k, ∀ t ∈ Set.Ioo (f i.castSucc) (f i.succ),
    ∀ x ∈ W, (1 - t) * a x + t * b x ≠ 0

/-- Sort the distinct roots strictly between the two generic endpoints.
The construction also works when no comparison changes. -/
theorem costIntervals (a b : Form n) (W : Finset (Fin n → ℝ))
    (ha : ∀ x ∈ W, a x ≠ 0) (hb : ∀ x ∈ W, b x ≠ 0) :
    ∃ k : ℕ, ∃ f : Fin (k+1) → ℝ, CostIntervals a b W f := by
  let root := fun x ↦ a x / (a x - b x)
  let S := insert (0 : ℝ) (insert 1 ((W.image root).filter fun t ↦ 0 < t ∧ t < 1))
  have mem (t : ℝ) : t ∈ S ↔ t = 0 ∨ t = 1 ∨
      (0 < t ∧ t < 1 ∧ ∃ x ∈ W, (1 - t) * a x + t * b x = 0) := by
    simp only [S, mem_insert, mem_filter, mem_image]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨⟨x,hx,he⟩,ht,ht'⟩
      refine ⟨ht,ht',x,hx,?_⟩
      have hn : a x - b x ≠ 0 := by
        intro hz
        have hzero : root x = 0 := by simp [root,hz]
        exact ht.ne (hzero.symm.trans he)
      have h := (div_eq_iff hn).mp he
      linarith
    · rintro ⟨ht,ht',x,hx,he⟩
      refine ⟨⟨x,hx,?_⟩,ht,ht'⟩
      have hn : a x - b x ≠ 0 := by
        intro hz
        rw [sub_eq_zero.mp hz] at he
        apply hb x hx
        linarith
      exact (div_eq_iff hn).mpr (by linarith)
  have hz := (mem 0).mpr (.inl rfl)
  have ho := (mem 1).mpr (.inr (.inl rfl))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ⟨0,hz⟩).ne'
  let g := S.orderEmbOfFin hk
  have range (t : ℝ) : (∃ i, g i = t) ↔ t ∈ S := by
    change t ∈ Set.range ⇑(S.orderEmbOfFin hk) ↔ _
    rw [range_orderEmbOfFin]
    rfl
  have bounds (i) : 0 ≤ g i ∧ g i ≤ 1 := by
    rcases (mem _).mp ((range _).mp ⟨i,rfl⟩) with e|e|⟨h,h',_⟩
    · simp [e]
    · simp [e]
    exact ⟨h.le,h'.le⟩
  obtain ⟨u,hu⟩ := (range _).mpr hz
  obtain ⟨v,hv⟩ := (range _).mpr ho
  have h0 : g 0 = 0 := (g.monotone (Fin.zero_le u)).trans_eq hu |>.antisymm (bounds _).1
  have h1 : g (Fin.last k) = 1 := (bounds _).2.antisymm (hv ▸ g.monotone (Fin.le_last v))
  refine ⟨k,g,g.strictMono,h0,h1,fun x hx ↦ ⟨ha x hx,hb x hx⟩,?_,?_⟩
  · intro i hi hj
    have hl := g.strictMono hi
    have hr := g.strictMono hj
    rw [h0] at hl
    rw [h1] at hr
    exact ((((mem _).mp ((range _).mp ⟨i,rfl⟩)).resolve_left hl.ne').resolve_left hr.ne).2.2
  · intro i t ht x hx he
    have hl := (bounds _).1.trans_lt ht.1
    have hr := ht.2.trans_le (bounds _).2
    obtain ⟨j,hj⟩ := (range t).mpr ((mem t).mpr (.inr (.inr ⟨hl,hr,x,hx,he⟩)))
    have hleft : i.castSucc < j := g.lt_iff_lt.mp (ht.1.trans_eq hj.symm)
    have hright : j < i.succ := g.lt_iff_lt.mp (hj.trans_lt ht.2)
    change i.val < j.val at hleft
    change j.val < i.val + 1 at hright
    omega

private theorem zero_between {F : ℝ → ℝ} (hF : Continuous F) {s t : ℝ}
    (hst : s ≤ t) (h : ¬ (F s ≤ 0 ↔ F t ≤ 0)) :
    ∃ z ∈ Set.Icc s t, F z = 0 := by
  by_cases hs : F s ≤ 0
  · have ht : 0 < F t := lt_of_not_ge fun ht ↦ h (iff_of_true hs ht)
    exact intermediate_value_Icc hst hF.continuousOn ⟨hs,ht.le⟩
  have ht : F t ≤ 0 := by_contra fun ht ↦ h (iff_of_false hs ht)
  exact intermediate_value_Icc' hst hF.continuousOn ⟨ht,(lt_of_not_ge hs).le⟩

namespace CostIntervals

theorem sameSign (h : CostIntervals a b W f) (i : Fin k) {s t : ℝ}
    (hs : s ∈ Set.Ioo (f i.castSucc) (f i.succ))
    (ht : t ∈ Set.Ioo (f i.castSucc) (f i.succ)) {x} (hx : x ∈ W) :
    (1-s) * a x + s * b x ≤ 0 ↔ (1-t) * a x + t * b x ≤ 0 := by
  let F := fun u : ℝ ↦ (1-u) * a x + u * b x
  have hc : Continuous F := by unfold F; fun_prop
  by_contra hn
  rcases le_total s t with hl|hl
  · obtain ⟨z,hz,he⟩ := zero_between hc hl hn
    exact h.avoids i z ⟨hs.1.trans_le hz.1,hz.2.trans_lt ht.2⟩ x hx he
  obtain ⟨z,hz,he⟩ := zero_between hc hl (fun e ↦ hn e.symm)
  exact h.avoids i z ⟨ht.1.trans_le hz.1,hz.2.trans_lt hs.2⟩ x hx he

/-- A reversed comparison between successive samples must tie at the
shared boundary, even if other comparisons also tie there. -/
theorem reversal (h : CostIntervals a b W f) {i j : Fin k} (hij : i.succ = j.castSucc)
    {s t : ℝ} (hs : s ∈ Set.Ioo (f i.castSucc) (f i.succ))
    (ht : t ∈ Set.Ioo (f j.castSucc) (f j.succ)) {x} (hx : x ∈ W)
    (hne : ¬ ((1-s) * a x + s * b x ≤ 0 ↔ (1-t) * a x + t * b x ≤ 0)) :
    (1 - f i.succ) * a x + f i.succ * b x = 0 := by
  let F := fun u : ℝ ↦ (1-u) * a x + u * b x
  have hc : Continuous F := by unfold F; fun_prop
  have hl := hs.2
  rw [hij] at hl
  obtain ⟨z,hz,he⟩ := zero_between hc (hl.trans ht.1).le hne
  rcases lt_trichotomy z (f i.succ) with e|e|e
  · exact (h.avoids i z ⟨hs.1.trans_le hz.1,e⟩ x hx he).elim
  · subst z
    exact he
  rw [hij] at e
  exact (h.avoids j z ⟨e,hz.2.trans_lt ht.2⟩ x hx he).elim

end CostIntervals

end GroupOptimization.TrimodularIP.Linkage
