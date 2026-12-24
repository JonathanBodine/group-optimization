import Mathlib
import TrimodularChallenges.Mass
import TrimodularIP.Rounding.LatticeSix
import GroupOptimization.Circuits.Rational
import GroupOptimization.LP.RationalPolyhedra

/-!
# Six-fold random rounding (lem:random-round)

We use the bounded-hull and vertex theorems of Paper II. The rounding proof
uses the residue lattice basis to clear vertex denominators as in §8.1.
We also give an alternative proof using row operations and Cramer's rule.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Finset Circuits Polyhedra
open scoped Classical

variable {ι κ : Type} {n m : ℕ}

namespace Sixfold

private theorem det_of_integral [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ)
    (h : ∀ i j, ∃ z : ℤ, M i j = z) : ∃ z : ℤ, M.det = z := by
  choose a ha using h
  refine ⟨(Matrix.of a).det, ?_⟩
  rw [Int.cast_det]
  exact congrArg Matrix.det (Matrix.ext ha)

/-- Subtract multiples of one nonintegral row from the others. -/
theorem tripleDet [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {g : κ → ℤ}
    (hg : ThirdRows M g) : ∃ z : ℤ, 3 * M.det = z := by
  choose a s hs h using hg
  by_cases hz : ∀ i, s i = 0
  · obtain ⟨z, he⟩ := det_of_integral M fun i j ↦ ⟨a i j, by simp [h, hz]⟩
    exact ⟨3 * z, by simp [he]⟩
  obtain ⟨k, hk⟩ := not_forall.mp hz
  have hsq : (s k : ℝ)^2 = 1 := by
    have hk' := abs_le.mp (hs k)
    rcases (show s k = 1 ∨ s k = -1 by omega) with e | e <;> norm_num [e]
  let c : κ → ℤ := fun i ↦ if i = k then 0 else -(s i * s k)
  let B : Matrix κ κ ℝ := Matrix.of fun i j ↦ M i j + (c i : ℝ) * M k j
  have hdet : B.det = M.det :=
    det_eq_of_forall_row_eq_smul_add_const (fun i ↦ (c i : ℝ)) k (by simp [c]) (fun _ _ ↦ rfl)
  have he : ∀ i j, ∃ z : ℤ, (B.updateRow k ((3 : ℝ) • B k)) i j = z := by
    intro i j
    by_cases hik : i = k
    · subst i
      refine ⟨3 * a k j + s k * g j, ?_⟩
      simp [B, c, h]
      ring
    · refine ⟨a i j - s i * s k * a k j, ?_⟩
      rw [updateRow_ne hik]
      simp only [B, Matrix.of_apply, c, ite_eq_right hik, h, Int.cast_neg, Int.cast_mul, Int.cast_sub]
      linear_combination -(s i : ℝ) * (g j : ℝ) / 3 * hsq
  obtain ⟨z, he⟩ := det_of_integral _ he
  rw [det_updateRow_smul, updateRow_eq_self, hdet] at he
  exact ⟨z, he⟩

private theorem replaceColumn [DecidableEq κ] {M : Matrix κ κ ℝ} {g : κ → ℤ}
    (hg : ThirdRows M g) (b : κ → ℤ) (k : κ) :
    ThirdRows (M.updateCol k (realVec b)) (Function.update g k 0) := by
  intro i
  obtain ⟨a, s, hs, h⟩ := hg i
  refine ⟨Function.update a k (b i), s, hs, fun j ↦ ?_⟩
  by_cases hj : j = k <;> simp [hj, h]

/-- All coordinates of the solution are integral after multiplication by six.
The denominator and each numerator are scaled by the same factor three. -/
theorem cramerSix [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {g b : κ → ℤ}
    (hg : ThirdRows M g) (hne : M.det ≠ 0) (hdet : |M.det| ≤ 1)
    {x : κ → ℝ} (hb : M *ᵥ x = realVec b) :
    ∃ v : κ → ℤ, realVec v = (6 : ℝ) • x := by
  obtain ⟨z, hz⟩ := tripleDet hg
  have hz' : (z : ℝ) ≠ 0 := hz ▸ mul_ne_zero (by norm_num) hne
  have hbound : |(z : ℝ)| ≤ 3 := by
    rw [← hz, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hz6 : z ∣ (6 : ℤ) := by
    have hzn : z ≠ 0 := by exact_mod_cast hz'
    have hzs : |z| ≤ 3 := by exact_mod_cast hbound
    obtain ⟨_, _⟩ := abs_le.mp hzs
    interval_cases z <;> norm_num at *
  obtain ⟨k, hk⟩ := hz6
  have hk' : (6 : ℝ) = z * (k : ℝ) := by exact_mod_cast hk
  have hcr : M.cramer (realVec b) = M.det • x := by
    rw [← hb, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  choose a ha using fun j ↦ tripleDet (replaceColumn hg b j)
  refine ⟨fun j ↦ a j * k, ?_⟩
  ext j
  have h : (M.updateCol j (realVec b)).det = M.det * x j := congrFun hcr j
  simp only [realVec_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, ← ha, h, hk', ← hz]
  ring

/-- A bounded LP with such a matrix has a finite random integral sixfold
rounding, using a decomposition into vertices of the original LP. -/
theorem boundedPolytope {A : Matrix (Fin m) (Fin n) ℝ} {g : Fin n → ℤ}
    (hg : ThirdRows A g) (hminor : ∀ f : Fin n → Fin m, |(A.submatrix f id).det| ≤ 1)
    (b : Fin m → ℤ) (hbound : ∃ t : ℝ, ∀ y ∈ feasible A (realVec b), ∀ j, |y j| ≤ t)
    {x : Fin n → ℝ} (hx : x ∈ feasible A (realVec b)) :
    ∃ (T : Type) (_ : Fintype T) (p : T → ℝ) (v : T → Fin n → ℤ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • realVec (v i) = (6 : ℝ) • x ∧
      ∀ i, A *ᵥ realVec (v i) ≤ (6 : ℝ) • realVec b := by
  rw [(bounded_hull A _ hbound).2] at hx
  obtain ⟨T, hT, p, y, hp, hp1, hy, he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hv (i : T) : ∃ v : Fin n → ℤ, realVec v = (6 : ℝ) • y i := by
    obtain ⟨_, f, hf, ht⟩ := ((facesAndVertices A (realVec b)).2.2 (y i)).mp (hy i)
    exact latticeSix (M := A.submatrix f id) (b := b ∘ f)
      (g := g) (fun j ↦ hg (f j)) hf (hminor f) (funext ht)
  choose v hv using hv
  refine ⟨T, hT, p, v, hp, hp1, ?_, ?_⟩
  · rw [← he, Finset.smul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [hv, smul_comm]
  · intro i
    rw [hv, mulVec_smul]
    exact fun j ↦ mul_le_mul_of_nonneg_left ((hy i).1 j) (by norm_num : (0 : ℝ) ≤ 6)

private theorem signedRows {M : Matrix ι (Fin n) ℝ} {g : Fin n → ℤ}
    (hg : ThirdRows M g) (hminor : ∀ f : Fin n → ι, |(M.submatrix f id).det| ≤ 1)
    (r : Fin m → ι) (s : Fin m → ℤ) (hs : ∀ i, |s i| = 1) :
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (s i : ℝ) * M (r i) j
    ThirdRows A g ∧ ∀ f : Fin n → Fin m, |(A.submatrix f id).det| ≤ 1 := by
  intro A
  constructor
  · intro i
    obtain ⟨a, t, ht, ha⟩ := hg (r i)
    refine ⟨fun j ↦ s i * a j, s i * t, by rwa [abs_mul, hs, one_mul], fun j ↦ ?_⟩
    simp only [A, Matrix.of_apply, ha, Int.cast_mul]
    ring
  · intro f
    let d : Fin n → ℝ := fun j ↦ s (f j)
    have he : A.submatrix f id = diagonal d * M.submatrix (r ∘ f) id := by
      ext i j
      rw [diagonal_mul]
      rfl
    have hd : |(diagonal d).det| = 1 := by
      rw [det_diagonal, Finset.abs_prod]
      exact prod_eq_one fun i _ ↦ by dsimp [d]; exact_mod_cast hs (f i)
    rw [he, det_mul, abs_mul, hd, one_mul]
    exact hminor _

/-- Row intervals for the original unscaled polytope. -/
def InBox (M : Matrix ι (Fin n) ℝ) (x y : Fin n → ℝ) : Prop :=
  ∀ i, (⌊(M *ᵥ x) i⌋ : ℝ) ≤ (M *ᵥ y) i ∧ (M *ᵥ y) i ≤ ⌈(M *ᵥ x) i⌉

private theorem boxBound {M : Matrix ι (Fin n) ℝ}
    (hid : ∀ j, ∃ i, ∀ y, (M *ᵥ y) i = y j) (x : Fin n → ℝ) :
    ∃ t : ℝ, ∀ y, InBox M x y → ∀ j, |y j| ≤ t := by
  refine ⟨∑ j, (|x j| + 1), fun y hy j ↦ ?_⟩
  obtain ⟨i, hi⟩ := hid j
  obtain ⟨hl, hu⟩ := hy i
  rw [hi, hi] at hl hu
  apply le_trans _ (single_le_sum (f := fun j ↦ |x j| + 1)
    (fun _ _ ↦ by positivity) (mem_univ j))
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x j), neg_le_abs (x j)],
    by linarith [Int.ceil_lt_add_one (x j), le_abs_self (x j)]⟩

/-- The floor/ceiling constraints are encoded with both signs to apply
Paper II's bounded-hull result. -/
theorem boxRounding [Fintype ι] {M : Matrix ι (Fin n) ℝ} {g : Fin n → ℤ}
    (hg : ThirdRows M g) (hminor : ∀ f : Fin n → ι, |(M.submatrix f id).det| ≤ 1)
    (hid : ∀ j, ∃ i, ∀ y, (M *ᵥ y) i = y j) (x : Fin n → ℝ) :
    ∃ (T : Type) (_ : Fintype T) (p : T → ℝ) (v : T → Fin n → ℤ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • realVec (v i) = (6 : ℝ) • x ∧
      ∀ i j, 6 * (⌊(M *ᵥ x) j⌋ : ℝ) ≤ (M *ᵥ realVec (v i)) j ∧
        (M *ᵥ realVec (v i)) j ≤ 6 * (⌈(M *ᵥ x) j⌉ : ℝ) := by
  let m := Fintype.card (ι ⊕ ι)
  let e : Fin m ≃ ι ⊕ ι := (Fintype.equivFin _).symm
  let r : Fin m → ι := fun i ↦ (e i).elim id id
  let s : Fin m → ℤ := fun i ↦ (e i).elim (fun _ ↦ 1) (fun _ ↦ -1)
  let b : Fin m → ℤ := fun i ↦ (e i).elim
    (fun j ↦ ⌈(M *ᵥ x) j⌉) (fun j ↦ -⌊(M *ᵥ x) j⌋)
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (s i : ℝ) * M (r i) j
  have hs (i) : |s i| = 1 := by unfold s; cases e i <;> simp
  obtain ⟨hA, hdet⟩ := signedRows hg hminor r s hs
  have hrow (i) (y) : (A *ᵥ y) i = (s i : ℝ) * (M *ᵥ y) (r i) := by
    simp only [A, mulVec, dotProduct, Matrix.of_apply, mul_assoc, mul_sum]
  have hboth (y : Fin n → ℝ) (t : ℝ) :
      A *ᵥ y ≤ t • realVec b ↔
      ∀ j, t * (⌊(M *ᵥ x) j⌋ : ℝ) ≤ (M *ᵥ y) j ∧
        (M *ᵥ y) j ≤ t * (⌈(M *ᵥ x) j⌉ : ℝ) := by
    constructor
    · intro h j
      constructor
      · simpa [hrow, b, r, s] using h (e.symm (.inr j))
      · simpa [hrow, b, r, s] using h (e.symm (.inl j))
    · intro h i
      rw [hrow]
      cases he : e i with
      | inl j => simpa [b, r, s, he] using (h j).2
      | inr j => simpa [b, r, s, he] using (h j).1
  have hfeas (y) : y ∈ feasible A (realVec b) ↔ InBox M x y := by
    change A *ᵥ y ≤ realVec b ↔ _
    simpa only [one_smul, one_mul, InBox] using hboth y 1
  obtain ⟨t, ht⟩ := boxBound hid x
  have hx := (hfeas x).mpr fun _ ↦ ⟨Int.floor_le _, Int.le_ceil _⟩
  obtain ⟨T, hT, p, v, hp, hp1, he, hv⟩ := boundedPolytope hA hdet b
    ⟨t, fun y hy ↦ ht y ((hfeas y).mp hy)⟩ hx
  exact ⟨T, hT, p, v, hp, hp1, he, fun i ↦ (hboth _ _).mp (hv i)⟩

end Sixfold

variable {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ}

theorem RoundingRows.thirds (h : RoundingRows D F γ) :
    ThirdRows ((realMat D).fromRows F) γ := by
  rintro (i | i)
  · exact ⟨D i, 0, by simp, fun j ↦ by simp [realMat]⟩
  · choose t ht using h.residue i
    refine ⟨t, 1, by simp, fun j ↦ ?_⟩
    change F i j = _
    rw [Int.cast_one]
    linarith [ht j]

variable [Fintype ι] [Fintype κ]

/-- **Six-fold random rounding** (lem:random-round). The finite probability
space T has masses p and values v. Every outcome obeys the support and
discrepancy bounds, including outcomes of probability zero. -/
theorem sixfoldRandomRounding (h : RoundingRows D F γ) {u : Fin n → ℝ}
    (hu : 0 ≤ realMat D *ᵥ u) :
    ∃ (T : Type) (_ : Fintype T) (p : T → ℝ) (v : T → Fin n → ℤ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • realVec (v i) = (6 : ℝ) • u ∧
      ∀ i, OnSupportFace D u (realVec (v i)) ∧
        ∀ j, |((realMat D).fromRows F *ᵥ (realVec (v i) - (6 : ℝ) • u)) j| ≤ 6 := by
  let M := (realMat D).fromRows F
  have hid (j) : ∃ i, ∀ y, (M *ᵥ y) i = y j := by
    obtain ⟨i, hi⟩ := h.identityRows j
    exact ⟨.inl i, hi⟩
  obtain ⟨T, hT, p, v, hp, hp1, he, hv⟩ := Sixfold.boxRounding h.thirds h.minor hid u
  refine ⟨T, hT, p, v, hp, hp1, he, fun i ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro j
    have hn : 0 ≤ (⌊(realMat D *ᵥ u) j⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (hu j)
    exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hn).trans (hv i (.inl j)).1
  · intro j hj
    have hb : 6 * (⌊(realMat D *ᵥ u) j⌋ : ℝ) ≤ (realMat D *ᵥ realVec (v i)) j ∧
        (realMat D *ᵥ realVec (v i)) j ≤ 6 * (⌈(realMat D *ᵥ u) j⌉ : ℝ) := hv i (.inl j)
    simp [hj] at hb
    exact le_antisymm hb.2 hb.1
  · intro j
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨hl, hr⟩ := hv i j
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((M *ᵥ u) j)],
      by linarith [Int.ceil_lt_add_one ((M *ᵥ u) j)]⟩

/-- Choose an outcome of loss at most its expectation. The desired scaling
of u is t. The paper uses t = 6/100 and t = 1/2. -/
theorem roundingSmallLoss (h : RoundingRows D F γ) {u : Fin n → ℝ}
    (hu : 0 ≤ realMat D *ᵥ u) (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ v : Fin n → ℤ, OnSupportFace D u (realVec v) ∧ L (realVec v) ≤ t * L u ∧
      ∀ j, |((realMat D).fromRows F *ᵥ (realVec v - t • u)) j| ≤ 6 := by
  have hscale : 0 ≤ realMat D *ᵥ ((t / 6) • u) := by
    rw [mulVec_smul]
    exact smul_nonneg (by positivity) hu
  obtain ⟨T, hT, p, v, hp, hp1, he, hv⟩ := sixfoldRandomRounding h hscale
  have heq : (6 : ℝ) • (t / 6) • u = t • u := by
    rw [smul_smul, show 6 * (t / 6) = t by ring]
  rw [heq] at he
  have hn : (univ : Finset T).Nonempty := by
    by_contra hnone
    rw [not_nonempty_iff_eq_empty.mp hnone, sum_empty] at hp1
    exact zero_ne_one hp1
  obtain ⟨i, _, hmin⟩ := exists_min_image univ (fun i ↦ L (realVec (v i))) hn
  obtain ⟨⟨hi, hface⟩, herror⟩ := hv i
  rw [heq] at herror
  refine ⟨v i, ⟨hi, ?_⟩, ?_, herror⟩
  · intro j hj
    exact hface j (by rw [mulVec_smul, Pi.smul_apply, hj, smul_zero])
  · calc
      L (realVec (v i)) = ∑ j, p j * L (realVec (v i)) := by rw [← sum_mul, hp1, one_mul]
      _ ≤ ∑ j, p j * L (realVec (v j)) :=
        sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hmin j hj) (hp j)
      _ = L (∑ j, p j • realVec (v j)) := by simp [map_sum]
      _ = t * L u := by rw [he, map_smul, smul_eq_mul]

end GroupOptimization.TrimodularIP
