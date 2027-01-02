import TrimodularIP.Sites.Cancellation

/-! # A bordered minor bounds a projected coefficient

Restrict the transposed free block to the support of the circuit.
One additional coordinate row suffices to make it full rank. Replace
that row by the site column and apply Cramer's rule.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

theorem support_dot (q : ι → ℝ) (x : ι → ℝ) (hx : support x ⊆ support q)
    (v : ι → ℝ) : v ⬝ᵥ x = ∑ i : support q, v i * x i := by
  rw [dotProduct,← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ support q)]
  refine add_eq_left.mpr (sum_eq_zero fun i _ ↦ ?_)
  rw [show x i.val = 0 from not_ne_iff.mp (fun hn ↦ i.property (hx hn)),mul_zero]

private theorem replace_row [DecidableEq ι] {B : Matrix (ι) (ι) ℝ} (hu : IsUnit B.det)
    {j : ι} {q : ι → ℝ} (hq : B *ᵥ q = Pi.single j 1) (w : ι → ℝ) :
    (B.updateRow j w).det = B.det * (w ⬝ᵥ q) := by
  have he : B.adjugate.col j = B.det • q := by
    apply Matrix.mulVec_injective_of_det_ne_zero hu.ne_zero
    rw [mulVec_smul,hq]
    ext i
    change (B * B.adjugate) i j = _
    rw [mul_adjugate, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, Pi.single_apply]
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  change B.adjugate.col j ⬝ᵥ w = _
  rw [he, smul_dotProduct, dotProduct_comm q w, smul_eq_mul]

theorem border (Q : Matrix ι (Fin n) ℝ) (hb : SquareMinorBound Q 1)
    (S : Set (Fin n)) (hi : ∀ j ∈ S, ∀ i, ∃ z : ℤ, Q i j = (z : ℝ))
    (hV : ∀ x, x ∈ orth V ↔ ∀ j ∈ S, Q.col j ⬝ᵥ x = 0)
    (q : ι → ℝ) (hq : Elementary (orth V) q) (a : ι) (ha : q a = 1)
    (k : Fin n) : |q ⬝ᵥ Q.col k| ≤ 1 := by
  let T := support q
  have ha' : a ∈ T := by simp [T,ha]
  let p : T := ⟨a,ha'⟩
  let C : Matrix (Option S) T ℝ := Matrix.of fun j i ↦
    match j with
    | none => if i = p then 1 else 0
    | some t => Q i.val t.val
  let r : T → ℝ := fun i ↦ q i
  have hr : C *ᵥ r = Pi.single none 1 := by
    ext j
    cases j with
    | none => simp [C,mulVec,dotProduct,r,p,ha]
    | some j =>
      have he := (hV q).mp hq.mem j j.property
      rw [support_dot q q Set.Subset.rfl] at he
      rw [Pi.single_eq_of_ne (by simp)]
      exact he
  have hinj : Injective C.mulVec := by
    apply (LinearMap.ker_eq_bot (f := C.mulVecLin)).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    let w : ι → ℝ := fun i ↦ if hi : i ∈ T then v ⟨i,hi⟩ else 0
    have he (i : T) : w i.val = v i := by simp [w,i.property]
    have hs : support w ⊆ support q := by
      intro i hi
      by_contra hn
      exact hi (dite_eq_right hn)
    have hw : w ∈ orth V := by
      rw [hV]
      intro j hj
      rw [support_dot q _ hs]
      simp only [he]
      exact congrFun hv (some ⟨j,hj⟩)
    have hw' : w a = 0 := by
      change w p.val = 0
      rw [he]
      have h := congrFun hv none
      simpa [C,mulVec,dotProduct] using h
    have hz := elementary_zero hq hw hs (by simp [ha] : q a ≠ 0) hw'
    exact funext fun i ↦ (he i).symm.trans (congrFun hz i.val)
  obtain ⟨f,hf⟩ := (BinaryMatroids.independent_iff_square C).mp (mulVec_injective_iff.mp hinj)
  let B := C.submatrix f id
  have exists_pivot : ∃ j, f j = none := by
    by_contra! hn
    have hz : B *ᵥ r = B *ᵥ 0 := by
      rw [mulVec_zero]
      ext j
      change (C *ᵥ r) (f j) = 0
      rw [hr,Pi.single_eq_of_ne (hn j)]
    have h := congrFun (Matrix.mulVec_injective_of_det_ne_zero hf hz) p
    exact one_ne_zero (ha.symm.trans h)
  obtain ⟨j,hj⟩ := exists_pivot
  have fi : Injective f := fun i l h ↦ by
    by_contra hn
    exact hf (det_zero_of_row_eq hn (show B i = B l by ext; simp [B,h]))
  have he : B *ᵥ r = Pi.single j 1 := by
    ext i
    change (C *ᵥ r) (f i) = _
    simp only [hr,Pi.single_apply,← hj,fi.eq_iff]
  have hZ (i l : T) : ∃ z : ℤ, B i l = (z : ℝ) := by
    change ∃ z : ℤ, C (f i) l = (z : ℝ)
    cases f i with
    | none => exact ⟨if l = p then 1 else 0,by simp [C]⟩
    | some t => exact hi t t.property l
  choose Z hz using hZ
  have hdet : 1 ≤ |B.det| := by
    have hB : B = realMat (Matrix.of Z) := Matrix.ext hz
    have hh : B.det = ((Matrix.of Z).det : ℝ) := by rw [hB]; exact (Int.cast_det _).symm
    have hn : (Matrix.of Z).det ≠ 0 := fun h ↦ hf (hh.trans (by rw [h,Int.cast_zero]))
    rw [hh]
    exact_mod_cast (Int.add_one_le_of_lt (abs_pos.mpr hn))
  let g := fun i ↦ match f i with
    | none => k
    | some t => t.val
  let w : T → ℝ := fun i ↦ Q i k
  have hu : B.updateRow j w = (Q.submatrix (Subtype.val : T → ι) g)ᵀ := by
    ext i l
    by_cases hi : i = j
    · simp [hi,w,g,hj]
    · have hn : f i ≠ none := fun h ↦ hi (fi (h.trans hj.symm))
      obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp hn
      simp [B,C,g,ht,hi]
  let e := (Fintype.equivFin T).symm
  have hm : |(B.updateRow j w).det| ≤ 1 := by
    rw [hu,det_transpose,← det_submatrix_equiv_self e]
    exact hb _ (Subtype.val ∘ e) (g ∘ e)
  rw [replace_row (isUnit_iff_ne_zero.mpr hf) he w,abs_mul] at hm
  rw [dotProduct_comm,support_dot q q Set.Subset.rfl]
  exact (le_mul_of_one_le_left (abs_nonneg _) hdet).trans hm

end Projection
end GroupOptimization.TrimodularIP.Sites
