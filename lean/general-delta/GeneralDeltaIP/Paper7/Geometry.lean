import GeneralDeltaIP.Paper7.Slice
import GeneralDeltaIP.FlatHits.Results
import GeneralDeltaIP.InteriorHull.Support

/-! # The two geometric steps for Lemma 7.3(2) -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix
open private image_hull wide_image from GeneralDeltaIP.FlatHits.Results

variable {r S J : ℕ} {R : Set (Fin r → ℝ)}

/-- Hit a prescribed residue in a rational finite hull. -/
theorem hit (fin : R.Finite) (ne : R.Nonempty) (rat : RationalPoints R)
    (hs : 0 < S) (hj : 0 < J)
    (hw : Wide R (S * (J : ℝ) * flatConstant r)) (u : Fin r → ℤ) :
    ∃ p : Fin r → ℤ, realGain (u + ((S * J : ℕ) : ℤ) • p) ∈ convexHull ℝ R := by
  let D := (S : ℝ) * J
  have hd : 0 < D := by unfold D; positivity
  let b := D⁻¹ • -realGain u
  let F := fun y : Fin r → ℝ => b + D⁻¹ • y
  have rq : RationalPoints (F '' R) := by
    rintro _ ⟨x,hx,rfl⟩ j
    obtain ⟨q,hq⟩ := rat x hx j
    refine ⟨((S : ℚ) * J)⁻¹ * (-(u j : ℚ)) + ((S : ℚ) * J)⁻¹ * q, ?_⟩
    simp [F, b, D, realGain, hq]
  have wide : Wide R (flatConstant r / D⁻¹) := by rw [div_inv_eq_mul, mul_comm]; exact hw
  obtain ⟨p,hp⟩ := elementaryFlat r (F '' R) (fin.image F) (ne.image F) rq
    (wide_image (inv_pos.mpr hd) wide b)
  obtain ⟨y,hy,h⟩ := image_hull R b D⁻¹ hp
  have he : D • realGain p = -realGain u + y := by
    rw [← h, smul_add]
    unfold b
    rw [smul_inv_smul₀ hd.ne', smul_inv_smul₀ hd.ne']
  have eq : realGain (u + ((S * J : ℕ) : ℤ) • p) = realGain u + D • realGain p := by
    ext
    simp [realGain, D]
  exact ⟨p, by rw [eq,he,add_neg_cancel_left]; exact hy⟩

theorem thick_convex (η : ℝ) (R : Set (Fin r → ℝ)) :
    Convex ℝ {w | ∃ y ∈ convexHull ℝ R, ∃ v ∈ cushion (convexHull ℝ R) η, w = y + v} := by
  rintro _ ⟨x,hx,_,⟨x₁,hx₁,x₂,hx₂,rfl⟩,rfl⟩ _ ⟨y,hy,_,⟨y₁,hy₁,y₂,hy₂,rfl⟩,rfl⟩
    a b ha hb hs
  have cv := convex_convexHull ℝ R
  refine ⟨_,cv hx hy ha hb hs,_,⟨_,cv hx₁ hy₁ ha hb hs,_,cv hx₂ hy₂ ha hb hs,rfl⟩,?_⟩
  rw [smul_add,smul_add,add_add_add_comm,smul_comm a η,smul_comm b η,
    ← smul_add,smul_sub a,smul_sub b,sub_add_sub_comm]

theorem cancel_cushion (fin : R.Finite) (ne : R.Nonempty) {η : ℝ} (hη : 0 ≤ η)
    {x : Fin r → ℝ}
    (inside : ∀ v ∈ cushion (convexHull ℝ R) η, ∃ y ∈ convexHull ℝ R,
      ∃ u ∈ cushion (convexHull ℝ R) η, x + v = y + u) : x ∈ convexHull ℝ R := by
  apply Hull.support fin
  intro c
  obtain ⟨u,hu,w,hw,_,top,low⟩ := Hull.extrema fin ne c
  have lin : IsLinearMap ℝ (fun z => c ⬝ᵥ z) :=
    ⟨dotProduct_add c,fun t z => dotProduct_smul t c z⟩
  have upper : ∀ y ∈ convexHull ℝ R, c ⬝ᵥ y ≤ c ⬝ᵥ u := fun _ hy =>
    convexHull_min (s := R) (fun z hz => top z hz) (convex_halfSpace_le lin (c ⬝ᵥ u)) hy
  obtain ⟨y,hy,_,⟨a,ha,b,hb,rfl⟩,he⟩ := inside _
    ⟨u,subset_convexHull ℝ R hu,w,subset_convexHull ℝ R hw,rfl⟩
  have e := congrArg (fun z => c ⬝ᵥ z) he
  simp only [dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul] at e
  have h := mul_le_mul_of_nonneg_left (sub_le_sub (upper _ ha) (low _ hb)) hη
  exact ⟨u,hu, by linarith [upper _ hy]⟩

end GroupOptimization.GeneralDeltaIP.Paper.S7
