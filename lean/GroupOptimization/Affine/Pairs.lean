import GroupOptimization.Affine.Scaled

/-!
# The pair table and its minor bounds

Paper II, Claim I.B. Write the scaled numerator as dT+(a+1)U.
For each signed pair (c,c') for the alphabet, the new coefficients
are -c' and c+(h-1)c'. Only the unit alphabet values can give a
second coefficient of magnitude two.
-/

namespace GroupOptimization.Affine

open Matrix Polyhedra IP

variable {ι κ : Type} {a h d x t b : ℤ} {Y T U : Matrix ι κ ℤ}

def whole (a x : ℤ) : ℤ := -rightOf a x

def extra (a h x : ℤ) : ℤ := leftOf a x + (h-1)*rightOf a x

theorem Ratio.identity (r : Ratio a h d) (t b : ℤ) :
    d*t + (a+1)*b = Affine.atParam a (b+(h-1)*t) (-t) := by
  rw [r.eq]
  unfold Affine.atParam
  ring

theorem Ratio.decode (r : Ratio a h d) (hx : Allowed a x) :
    x = d * whole a x + (a+1)*extra a h x := by
  rw [r.identity, whole, extra, neg_neg, mul_neg, add_neg_cancel_right]
  exact decompose r.large hx

theorem Ratio.extra_unit (r : Ratio a h d) (hx : Allowed a x) (hn : |x| ≠ 1) :
    |extra a h x| ≤ 1 := by
  have hl : |leftOf a x| ≤ 1 := left_ternary (of fun (_ _ : Unit) ↦ x) a () ()
  have hr : |rightOf a x| ≤ 1 := right_ternary (of fun (_ _ : Unit) ↦ x) a () ()
  have he := decompose r.large hx
  unfold extra
  unfold atParam at he
  rcases r.branch with hh|hh
  · simpa [hh] using hl
  · rcases ternary_cases hl with hs|hs|hs <;> rcases ternary_cases hr with ht|ht|ht <;>
      rw [hs,ht] at he ⊢ <;> simp [hh] <;> exfalso <;> apply hn <;> rw [he] <;> ring_nf <;> decide

theorem Scaled.decompose (hy : Scaled a d Y) (r : Ratio a h d) (hn : ∀ i j, |Y i j| ≠ 1) :
    Y = d • Y.map (whole a) + (a+1) • Y.map (extra a h) ∧
    Ternary (Y.map (whole a)) ∧ Ternary (Y.map (extra a h)) := by
  refine ⟨Matrix.ext fun i j ↦ r.decode (hy.entry r.ne i j), ?_, ?_⟩
  · intro i j
    rw [Matrix.map_apply, whole, abs_neg]
    exact right_ternary Y a i j
  · exact fun i j ↦ r.extra_unit (hy.entry r.ne i j) (hn i j)

theorem Ratio.congruence (r : Ratio a h d) (hx : Allowed a (d*t + (a+1)*b)) :
    ∃ c c', |c| ≤ 1 ∧ |c'| ≤ 1 ∧ a+1 ∣ t-c' ∧
      atParam a (b+(h-1)*t) (-t) = atParam a c (-c') := by
  rw [r.identity] at hx
  obtain ⟨c,c',hc,hc',he⟩ := hx.pair
  refine ⟨c,-c',hc,by simpa,?_,by simpa⟩
  unfold atParam at he
  exact ⟨t+c'+(b+(h-1)*t)-c,by linarith⟩

theorem Scaled.controlWith (test : NoTwo T → Ternary T → TotallyUnimodular T) (hy : Scaled a d Y) (r : Ratio a h d)
    (he : Y = d • T + (a+1) • U) (ht : Ternary T) (hu : Cross U) :
    TotallyUnimodular T ∧ ∀ k (f : Fin k → ι) (g : Fin k → κ),
      |(1-h)*(T.submatrix f g).det - slope (T.submatrix f g) (U.submatrix f g)| ≤ 1 := by
  have hs := (scaled_iff r.ne he hu).mp hy
  have ha := r.large
  have hm : TotallyUnimodular T := by
    refine test (noTwo_of_congr (show 4 ≤ a+1 by omega) ?_) ht
    intro k f g
    obtain ⟨c,c',_,hc',hd,_⟩ := r.congruence (hs k f g)
    exact ⟨c',hc',hd⟩
  refine ⟨hm, fun k f g ↦ ?_⟩
  obtain ⟨c,c',hc,hc',hd,heq⟩ := r.congruence (hs k f g)
  have hb := tu_minor hm f g
  have hh := small_equal hd (by omega)
  have h₀ : (1-h)*(T.submatrix f g).det - slope (T.submatrix f g) (U.submatrix f g) = -c := by
    apply mul_left_cancel₀ (show a+1 ≠ 0 by omega)
    rw [← hh] at heq
    unfold atParam at heq
    linarith
  rwa [h₀, abs_neg]

end GroupOptimization.Affine
