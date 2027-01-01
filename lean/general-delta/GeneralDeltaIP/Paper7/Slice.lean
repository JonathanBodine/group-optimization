import GeneralDeltaIP.Paper7.Width

/-! # Lemma 7.3(1), slicing at the nearest integer midpoint

The slice uses a common contraction of all the generating points
towards the segment between the two supporting points.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Gain.Flat Matrix
open private along from GeneralDeltaIP.FlatSlice.Results

variable {n : ℕ} {S : Set (Fin (n+1) → ℝ)} {D : ℝ}

private theorem ends (wide : Wide S D)
    (short : ∀ x ∈ S, ∀ y ∈ S, x 0 - y 0 ≤ D) :
    ∃ l ∈ S, ∃ u ∈ S, u 0 - l 0 = D ∧ ∀ x ∈ S, l 0 ≤ x 0 ∧ x 0 ≤ u 0 := by
  let a : Fin (n+1) → ℤ := Pi.single 0 1
  have ha : a ≠ 0 := fun e => by simpa [a] using congrFun e 0
  obtain ⟨u,hu,l,hl,hd⟩ := wide a ha
  have eq : realGain a = Pi.single 0 (1 : ℝ) := by
    funext i
    by_cases h : i = 0 <;> simp [realGain, a, h]
  rw [eq, single_dotProduct, one_mul, Pi.sub_apply] at hd
  refine ⟨l,hl,u,hu,(short u hu l hl).antisymm hd,fun x hx => ?_⟩
  constructor <;> linarith [short x hx l hl, short u hu x hx]

private theorem slice_rational (rat : RationalPoints S) {l u : Fin (n+1) → ℝ}
    (hl : l ∈ S) (hu : u ∈ S) (heq : u 0 - l 0 = D) {a b : ℝ}
    (ha : a = (D-1)/(2*D)) (hb : b = 1-a) (t : ℤ) :
    RationalPoints ((fun x : Fin (n+1) → ℝ =>
      (a • x + b • (l + (((t : ℝ) - a * x 0) / b - l 0) • (D⁻¹ • (u - l)))) ∘ Fin.succ) '' S) := by
  rintro _ ⟨x,hx,rfl⟩ j
  choose L hL using rat l hl
  choose U hU using rat u hu
  choose X hX using rat x hx
  let d := U 0 - L 0
  let A := (d - 1) / (2*d)
  let B := 1 - A
  have hd : (d : ℝ) = D := by simp [d, hL, hU, heq]
  have ha' : (A : ℝ) = a := by simp [A, hd, ha]
  have hb' : (B : ℝ) = b := by simp [B, ha', hb]
  refine ⟨A * X j.succ + B * (L j.succ + (((t : ℚ) - A * X 0) / B - L 0) *
    (d⁻¹ * (U j.succ - L j.succ))), ?_⟩
  simp [ha', hb', hd, hL, hU, hX, mul_add]

private theorem central (rat : RationalPoints S)
    {l u : Fin (n+1) → ℝ} (hl : l ∈ S) (hu : u ∈ S)
    (heq : u 0 - l 0 = D) (bounds : ∀ x ∈ S, l 0 ≤ x 0 ∧ x 0 ≤ u 0)
    (hD : 1 ≤ D) :
    ∃ (t : ℤ) (e : Fin (n+1) → ℝ) (p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ),
      RationalPoints ((fun x => p x ∘ Fin.succ) '' S) ∧
      (∀ x ∈ S, p x ∈ convexHull ℝ S ∧ p x 0 = (t : ℝ)) ∧
      ∀ x ∈ S, ∀ y ∈ S, p x - p y = ((D-1)/(2*D)) • (x - y - (x 0 - y 0) • e) := by
  have pos : 0 < D := by linarith
  let e := D⁻¹ • (u - l)
  have he : e 0 = 1 := by
    change D⁻¹ * (u 0 - l 0) = 1
    rw [heq, inv_mul_cancel₀ pos.ne']
  let a := (D-1)/(2*D)
  let b := 1-a
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 < b := sub_pos.mpr ((div_lt_one (by positivity : 0 < 2*D)).mpr (by linarith))
  have eq : a * D = (D-1)/2 := by unfold a; field_simp
  let t := round ((l 0 + u 0) / 2)
  have close : |(l 0 + u 0) / 2 - (t : ℝ)| ≤ 1/2 := abs_sub_round _
  let s (x : Fin (n+1) → ℝ) := ((t : ℝ) - a * x 0) / b - l 0
  let p (x : Fin (n+1) → ℝ) := a • x + b • (l + s x • e)
  refine ⟨t,e,p,slice_rational rat hl hu heq rfl rfl t,?_,?_⟩
  · intro x hx
    obtain ⟨lo, hi⟩ := bounds x hx
    have range : a * (u 0 - l 0) = (D-1)/2 := by rw [heq, eq]
    have low : 0 ≤ s x := by
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hb).mpr
      unfold b
      linarith [(abs_le.mp close).2, mul_le_mul_of_nonneg_left hi ha]
    have high : s x ≤ D := by
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hb).mpr
      unfold b
      linarith [(abs_le.mp close).1, mul_le_mul_of_nonneg_left lo ha]
    refine ⟨convex_convexHull ℝ S (subset_convexHull ℝ S hx) (along hl hu pos low high)
      ha hb.le (by unfold b; ring), ?_⟩
    simp only [p, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    field_simp
    ring
  · intro x _ y _
    change p x - p y = a • _
    funext i
    simp only [p, s, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

private theorem tail (wide : Wide S D) (hD : 1 ≤ D)
    (short : ∀ x ∈ S, ∀ y ∈ S, x 0 - y 0 ≤ D)
    {e : Fin (n+1) → ℝ} {p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ}
    (diff : ∀ x ∈ S, ∀ y ∈ S, p x - p y =
      ((D-1)/(2*D)) • (x - y - (x 0 - y 0) • e)) :
    Wide ((fun x => p x ∘ Fin.succ) '' S) ((D-1)/4) := by
  intro b hb
  let α := realGain b ⬝ᵥ (e ∘ Fin.succ)
  let k := round α
  have ne : (Fin.cons (-k) b : Fin (n+1) → ℤ) ≠ 0 := by
    intro h
    exact hb (funext fun i => by simpa using congrFun h i.succ)
  obtain ⟨x,hx,y,hy,h⟩ := wide _ ne
  refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  have bound : |x 0 - y 0| ≤ D :=
    abs_le.mpr ⟨by linarith only [short y hy x hx],short x hx y hy⟩
  have loss : (x 0 - y 0) * (α - (k : ℝ)) ≤ D * (1/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul bound (abs_sub_round _) (abs_nonneg _) ((abs_nonneg _).trans bound)
  rw [tail_reading,Int.cast_neg,Pi.sub_apply] at h
  change (D-1)/4 ≤ realGain b ⬝ᵥ ((p x - p y) ∘ Fin.succ)
  rw [diff x hx y hy]
  change (D-1)/4 ≤ realGain b ⬝ᵥ (((D-1)/(2*D)) •
    ((x - y) ∘ Fin.succ - (x 0 - y 0) • (e ∘ Fin.succ)))
  rw [dotProduct_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have pos : 0 < D := by linarith
  calc
    _ = (D-1)/(2*D) * (D/2) := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by positivity))
      change D/2 ≤ realGain b ⬝ᵥ ((x - y) ∘ Fin.succ) - (x 0 - y 0) * α
      linarith only [loss,h]

theorem elementaryFlat : ElementaryFlat := by
  intro r
  induction r with
  | zero =>
    rintro S _ ⟨x,hx⟩ _ _
    refine ⟨0, subset_convexHull ℝ _ ?_⟩
    rw [Subsingleton.elim (realGain (0 : Fin 0 → ℤ)) x]
    exact hx
  | succ n ih =>
    intro S fin _ rat wide
    have step : flatConstant (n+1) = 4 * flatConstant n + 1 := by
      unfold flatConstant
      rw [pow_succ]
      ring
    have lower : 1 ≤ flatConstant (n+1) := by
      rw [step,flatConstant]
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := n)]
    obtain ⟨D,R,le,hf,hr,hw,short,back⟩ := rotate fin rat (zero_lt_one.trans_le lower) wide
    obtain ⟨l,hl,u,hu,eq,bds⟩ := ends hw short
    obtain ⟨t,e,p,rp,hp,diff⟩ := central hr hl hu eq bds (lower.trans le)
    have wit := tail hw (lower.trans le) short diff
    obtain ⟨z,hz⟩ := ih _ (hf.image _) (Set.Nonempty.image _ ⟨_,hl⟩) rp (wit.lower (by linarith))
    exact back (slice_pull hp hz)

end GroupOptimization.GeneralDeltaIP.Paper.S7
