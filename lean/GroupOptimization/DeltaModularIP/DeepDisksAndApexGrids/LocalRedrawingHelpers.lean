import Challenges.DeltaModularIP.Shared.WorkingSquares
import GroupOptimization.DeltaModularIP.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

namespace GroupOptimization.DeltaModularIP

open scoped Classical Sym2
open Deep
open PlaneWall (Sphere)

variable {α β ι : Type}

open Relation (ReflTransGen)
open Real (pi)
open Topology

lemma localRedrawing_aux_range (o a b : ℂ) :
    0 ≤ angle o a b ∧ angle o a b < 2 * pi := by
  have := Complex.neg_pi_lt_arg ((b-o)/(a-o))
  have := Complex.arg_le_pi ((b-o)/(a-o))
  have := Real.pi_pos
  dsimp only [angle]
  split <;> constructor <;> linarith

lemma localRedrawing_aux_coe {o a b : ℂ} (ha : a ≠ o) (hb : b ≠ o) :
    (angle o a b : Real.Angle) = ((b-o).arg : Real.Angle) - (a-o).arg := by
  rw [← Complex.arg_div_coe_angle (sub_ne_zero.mpr hb) (sub_ne_zero.mpr ha)]
  dsimp only [angle]
  split
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  rfl

lemma localRedrawing_aux_real {o a b : ℂ} {r : ℝ} (hr : 0 ≤ r ∧ r < 2*pi)
    (h : (angle o a b : Real.Angle) = r) : angle o a b = r := by
  apply AddCircle.injOn_coe_Ico (2*pi) 0 _ _ h
  · simpa only [Set.mem_Ico, zero_add] using localRedrawing_aux_range o a b
  simpa only [Set.mem_Ico, zero_add] using hr

lemma localRedrawing_aux_add {o a b c : ℂ} (ha : a ≠ o) (hb : b ≠ o) (hc : c ≠ o)
    (lt : angle o a b + angle o b c < 2*pi) :
    angle o a c = angle o a b + angle o b c := by
  apply localRedrawing_aux_real ⟨add_nonneg (localRedrawing_aux_range _ _ _).1
    (localRedrawing_aux_range _ _ _).1, lt⟩
  rw [Real.Angle.coe_add, localRedrawing_aux_coe ha hb, localRedrawing_aux_coe hb hc,
    localRedrawing_aux_coe ha hc]
  abel

lemma localRedrawing_aux_order {o a b z : ℂ} (ha : a ≠ o) (hb : b ≠ o) (hz : z ≠ o)
    (h : 0 < angle o a z) (lt : angle o a z < angle o a b) :
    angle o b a < angle o b z := by
  have ht := (localRedrawing_aux_range o a b).2
  have l : angle o b a = 2*pi - angle o a b := by
    apply localRedrawing_aux_real ⟨by linarith, by linarith⟩
    rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, localRedrawing_aux_coe ha hb,
      localRedrawing_aux_coe hb ha]
    abel
  rw [localRedrawing_aux_add hb ha hz (by linarith)]
  exact lt_add_of_pos_right _ h

private lemma localRedrawing_aux_ray {o a b : ℂ} {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (h : s • (a-o) = t • (b-o)) (le : t ≤ s) : a ∈ segment ℝ o b := by
  rw [segment_eq_image']
  refine ⟨t/s, ⟨div_nonneg ht hs.le, (div_le_one hs).mpr le⟩, ?_⟩
  dsimp only
  rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hs.ne', add_sub_cancel]

private lemma localRedrawing_aux_overlap {o a b z : ℂ}
    (ha : z ∈ segment ℝ o a) (hb : z ∈ segment ℝ o b) (ne : z ≠ o) :
    a ∈ segment ℝ o b ∨ b ∈ segment ℝ o a := by
  rw [segment_eq_image'] at ha hb
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, h⟩ := hb
  have eq := add_left_cancel h
  rcases le_total s t with le | le
  · exact .inr (localRedrawing_aux_ray (ht.1.lt_of_ne (by rintro rfl; exact ne (h.symm.trans (by simp))))
      hs.1 eq le)
  exact .inl (localRedrawing_aux_ray (hs.1.lt_of_ne (by rintro rfl; simp at ne))
    ht.1 eq.symm le)

lemma localRedrawing_aux_positive {o a b : ℂ} (ha : a ≠ o)
    (ab : a ∉ segment ℝ o b) (ba : b ∉ segment ℝ o a) : 0 < angle o a b := by
  by_contra! hn
  let z := (b-o)/(a-o)
  have he : z.arg = 0 := by
    have neg := Complex.neg_pi_lt_arg z
    change (if z.arg < 0 then z.arg + 2*pi else z.arg) ≤ 0 at hn
    split at hn <;> linarith [Real.pi_pos]
  obtain ⟨pos, im⟩ := Complex.arg_eq_zero_iff.mp he
  have eq : (1 : ℝ) • (b-o) = z.re • (a-o) := by
    have ez : (z.re : ℂ) = z := Complex.ext rfl im.symm
    rw [one_smul, Complex.real_smul, ez]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ha)).symm
  rcases le_total z.re 1 with le | le
  · exact ba (localRedrawing_aux_ray zero_lt_one pos eq le)
  exact ab (localRedrawing_aux_ray (lt_of_lt_of_le zero_lt_one le) zero_le_one eq.symm le)

lemma localRedrawing_aux_straight {γ : Type} {H : SimpleGraph γ} {p : γ → ℂ}
    (inj : Function.Injective p)
    (vert : ∀ x y, H.Adj x y → ∀ z, p z ∈ segment ℝ (p x) (p y) → z = x ∨ z = y)
    (cross : ∀ x y u v, H.Adj x y → H.Adj u v → x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      Disjoint (segment ℝ (p x) (p y)) (segment ℝ (p u) (p v))) : Straight H p := by
  have meet {a b c z} (ab : H.Adj a b) (ac : H.Adj a c) (ne : b ≠ c)
      (hb : z ∈ segment ℝ (p a) (p b)) (hc : z ∈ segment ℝ (p a) (p c)) : z = p a := by
    by_contra he
    rcases localRedrawing_aux_overlap hb hc he with h | h
    · exact (vert _ _ ac _ h).elim ab.ne.symm ne
    exact (vert _ _ ab _ h).elim ac.ne.symm ne.symm
  refine ⟨inj, vert, ?_⟩
  rintro x y u v a b ne z ⟨hz, hw⟩
  by_cases e : x = u
  · subst u
    rw [meet a b (fun h ↦ ne (by rw [h])) hz hw]
    simp
  by_cases f : x = v
  · subst v
    rw [segment_symm] at hw
    rw [meet a b.symm (fun h ↦ ne (by rw [h, Sym2.eq_swap])) hz hw]
    simp
  by_cases g : y = u
  · subst u
    rw [segment_symm] at hz
    rw [meet a.symm b (fun h ↦ ne (by rw [h, Sym2.eq_swap])) hz hw]
    simp
  by_cases k : y = v
  · subst v
    rw [segment_symm] at hz hw
    rw [meet a.symm b.symm e hz hw]
    simp
  exact (Set.disjoint_left.mp (cross _ _ _ _ a b e f g k) hz hw).elim

end GroupOptimization.DeltaModularIP
end
