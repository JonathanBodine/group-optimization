import GeneralDeltaIP.BasicBox.Results
import GeneralDeltaIP.ThinLift.Divide
import GeneralDeltaChallenges.Flexible

/-! # A margin of 1/d from a single full pivot

Clear the free part of a box vertex with its actual signed pivot
determinant. No common multiple of all minors is needed.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet

open Gain Terrain Matrix Finset
open scoped Classical
open private off_support from GeneralDeltaIP.BasicLift.Results

variable {J : Type} [Fintype J] [DecidableEq J] {N d : ℕ}
    {A : Matrix J (Fin N) ℤ}

private theorem denominator (h : MaxMinors A d) (F : Finset (Fin N))
    (x : Fin N → ℝ) (b : J → ℤ)
    (hx : On F x) (he : realMatrix A *ᵥ x = (fun j ↦ (b j : ℝ)))
    (ind : ∀ w : Fin N → ℝ, On F w → realMatrix A *ᵥ w = 0 → w = 0) :
    ∃ l : ℤ, l ≠ 0 ∧ l.natAbs ≤ d ∧ ∀ i, ∃ t : ℤ, (l : ℝ)*x i = t := by
  obtain ⟨I,hI,outside⟩ := BasicLift.pivot h F
  let D := A.submatrix id I
  let v := D.adjugate *ᵥ b
  have hv : D *ᵥ v = D.det • b := by
    unfold v
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  have ex : ∃ y : Fin N → ℤ, On F y ∧ A *ᵥ y = D.det • b := by
    refine ⟨∑ i, Pi.single (I i) (v i),?_,?_⟩
    · intro j hj
      rw [Finset.sum_apply]
      apply sum_eq_zero
      intro i _
      by_cases hji : j = I i
      · subst j
        have hz : (D.adjugate *ᵥ b) i = 0 := off_support hx he (outside i hj)
        simp [v,hz]
      · exact Pi.single_eq_of_ne hji _
    · rw [← hv,mulVec_sum]
      simp_rw [mulVec_single]
      funext j
      rw [Finset.sum_apply]
      rfl
  obtain ⟨y,hy,eq⟩ := ex
  let z : Fin N → ℝ := fun i ↦ y i
  have hz : realMatrix A *ᵥ z = (D.det : ℝ) • (fun j ↦ (b j : ℝ)) := by
    funext j
    refine ((Int.castRingHom ℝ).map_mulVec A y j).symm.trans ?_
    simp [eq]
  have unique : (D.det : ℝ) • x - z = 0 := by
    refine ind _ ?_ ?_
    · intro i hi
      simp [z,hx i hi,hy i hi]
    · rw [mulVec_sub,mulVec_smul,he,hz,sub_self]
  exact ⟨D.det,hI,h.bound I,fun i ↦ ⟨y i,congrFun (sub_eq_zero.mp unique) i⟩⟩

private theorem margin (h : MaxMinors A d) (hd : 0 < d) (y : Fin N → ℝ) (b : J → ℤ)
    (box : Load y 1) (he : realMatrix A *ᵥ y = (fun j ↦ (b j : ℝ)))
    (ind : ∀ w : Fin N → ℝ, On (free y) w → realMatrix A *ᵥ w = 0 → w = 0) :
    ∀ i, y i ≠ 0 → 1/(d : ℝ) ≤ y i := by
  classical
  let z : Fin N → ℤ := fun i ↦ if y i = 1 then 1 else 0
  let u : Fin N → ℝ := fun i ↦ z i
  have hs : On (free y) (y - u) := by
    intro i hi
    by_cases e : y i = 1
    · simp [u, z, e]
    have hz : y i = 0 := by
      by_contra hn
      exact hi (mem_free.mpr ⟨lt_of_le_of_ne (box i).1 (Ne.symm hn),
        lt_of_le_of_ne (box i).2 e⟩)
    simp [u, z, hz]
  have hu : realMatrix A *ᵥ u = (fun j ↦ ((A *ᵥ z) j : ℝ)) :=
    funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A z j).symm
  have hr : realMatrix A *ᵥ (y - u) = (fun j ↦ ((b - A *ᵥ z) j : ℝ)) := by
    rw [mulVec_sub, he, hu]
    ext j
    simp
  obtain ⟨l,nz,le,clear⟩ := denominator h _ _ _ hs hr ind
  intro i hi
  obtain ⟨t,ht⟩ := clear i
  have val : (l : ℝ) * y i = ((t + l * z i : ℤ) : ℝ) := by
    rw [Int.cast_add,Int.cast_mul,← ht,Pi.sub_apply,mul_sub,sub_add_cancel]
  have nonzero : t + l*z i ≠ 0 := by
    intro eq
    rw [eq,Int.cast_zero] at val
    exact (mul_ne_zero (Int.cast_ne_zero.mpr nz) hi) val
  have low : (1:ℝ) ≤ |(l : ℝ) * y i| := by
    rw [val,← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |t+l*z i| from Int.add_one_le_of_lt (abs_pos.mpr nonzero))
  rw [abs_mul,abs_of_nonneg (box i).1] at low
  have bound : |(l : ℝ)| ≤ (d : ℝ) := by
    simpa using (Nat.cast_le.mpr le : (l.natAbs : ℝ) ≤ d)
  apply (div_le_iff₀ (by positivity : 0 < (d : ℝ))).mpr
  rw [mul_comm]
  exact low.trans (mul_le_mul_of_nonneg_right bound (box i).1)

theorem move {h r m : ℕ} (hd : 0 < d) {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} (bound : MaxMinors (fromRows T W) d)
    (F S : Finset (Fin N)) (x : Fin N → ℝ) (p : Fin r → ℤ)
    (hx : On F x) (box : Load x 1)
    (ker : realMatrix T *ᵥ x = 0) (gain : realMatrix W *ᵥ x = (m : ℝ) • realGain p)
    (small : ∑ i ∈ S, x i < 1/(d : ℝ)) :
    ∃ y, On (F \ S) y ∧ Load y 1 ∧ realMatrix T *ᵥ y = 0 ∧
      realMatrix W *ᵥ y = (m : ℝ) • realGain p ∧ ∀ i, y i ≠ 0 → 1/(d : ℝ) ≤ y i := by
  obtain ⟨y,hy,hybox,eq,le,ind⟩ := vertex (fromRows T W) F S x hx box
  have read := eq.trans (stacked_reading ker gain)
  have gap := margin bound hd y _ hybox read ind
  obtain ⟨yt,yw⟩ := split_reading read
  refine ⟨y,?_,hybox,yt,yw,gap⟩
  intro i hi
  by_cases live : i ∈ F
  · have hit : i ∈ S := Classical.byContradiction fun miss ↦ hi (mem_sdiff.mpr ⟨live,miss⟩)
    by_contra nz
    exact small.not_ge ((gap i nz).trans
      ((single_le_sum (f := y) (fun j _ ↦ (hybox j).1) hit).trans le))
  exact hy i live

end GroupOptimization.GeneralDeltaIP.Paper.S7.Sheet
