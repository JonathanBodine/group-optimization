import GroupOptimization.Circuits.Frames
import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# Completing a minor with identity rows

Lemma 3.2(a) and the position-face restrictions use this calculation.
The row sets can contain duplicates. Coordinates can also be reoriented
independently, or selected more than once.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Finset Function Circuits
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {R : Matrix ι (Fin n) ℝ}
  {S : Matrix κ (Fin n) ℝ} {T : Matrix τ (Fin n) ℝ} {d : ℝ}

/-- A bound on ordered maximal minors, with the columns in their given order. -/
def FullMinorBound (R : Matrix ι (Fin n) ℝ) (d : ℝ) : Prop :=
  ∀ I : Fin n → ι, |(R.submatrix I id).det| ≤ d

/-- Every square minor, including the empty one. -/
def SquareMinorBound (R : Matrix ι (Fin n) ℝ) (d : ℝ) : Prop :=
  ∀ (s : ℕ) (I : Fin s → ι) (J : Fin s → Fin n), |(R.submatrix I J).det| ≤ d

/-- Each row of S is a signed row of R. No distinctness is assumed. -/
def SignedRows (R : Matrix ι (Fin n) ℝ) (S : Matrix κ (Fin n) ℝ) : Prop :=
  ∀ i, ∃ j a, |a| = (1 : ℝ) ∧ ∀ k, S i k = a * R j k

theorem SignedRows.refl (R : Matrix ι (Fin n) ℝ) : SignedRows R R :=
  fun i ↦ ⟨i,1,abs_one,by simp⟩

theorem SignedRows.trans (h : SignedRows R S) (h' : SignedRows S T) : SignedRows R T := by
  intro i
  obtain ⟨j,a,ha,he⟩ := h' i
  obtain ⟨k,b,hb,hf⟩ := h j
  exact ⟨k,a*b,by rw [abs_mul,ha,hb,mul_one],fun l ↦ by rw [he,hf,mul_assoc]⟩

theorem SignedRows.fromRows (h : SignedRows R S) (h' : SignedRows R T) :
    SignedRows R (S.fromRows T) := by
  rintro (i|i)
  · exact h i
  · exact h' i

theorem SignedRows.mul {s : ℕ} (h : SignedRows R S) (A : Matrix (Fin n) (Fin s) ℝ) :
    SignedRows (R * A) (S * A) := by
  intro i
  obtain ⟨j,a,ha,he⟩ := h i
  exact ⟨j,a,ha,fun k ↦ by simp only [Matrix.mul_apply, he, mul_assoc, mul_sum]⟩

theorem SignedRows.minor (h : SignedRows R S) {s : ℕ} (I : Fin s → κ) (J : Fin s → Fin n) :
    ∃ I' : Fin s → ι, |(S.submatrix I J).det| = |(R.submatrix I' J).det| := by
  choose f a ha he using h
  refine ⟨f ∘ I,?_⟩
  have eq : S.submatrix I J = diagonal (a ∘ I) * R.submatrix (f ∘ I) J := by
    ext i j
    rw [diagonal_mul]
    exact he (I i) (J j)
  rw [eq,det_mul,det_diagonal,abs_mul,Finset.abs_prod]
  simp [ha]

theorem FullMinorBound.select (h : FullMinorBound R d) (hs : SignedRows R S) :
    FullMinorBound S d := by
  intro I
  obtain ⟨J,he⟩ := hs.minor I id
  exact he.trans_le (h J)

theorem SquareMinorBound.select (h : SquareMinorBound R d) (hs : SignedRows R S) :
    SquareMinorBound S d := by
  intro s I J
  obtain ⟨K,he⟩ := hs.minor I J
  exact he.trans_le (h s K J)

/-- Extend the selected columns to an equivalence. With the unused identity
rows below the minor, the permuted full matrix is block triangular. -/
theorem completeMinor (hi : ∀ j, ∃ i, ∀ k, R i k = if j = k then 1 else 0)
    {s : ℕ} (I : Fin s → ι) (J : Fin s → Fin n) (hj : Injective J) :
    ∃ f : Fin n → ι, (R.submatrix I J).det = (R.submatrix f id).det := by
  choose u hu using hi
  let C := {j // j ∉ Set.range J}
  let e : Fin s ⊕ C ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective J hj) (Equiv.refl C)).trans
      (Equiv.sumCompl (fun j ↦ j ∈ Set.range J))
  let g : Fin s ⊕ C → ι := Sum.elim I (fun j ↦ u j.val)
  let f := g ∘ e.symm
  have hg (x : Fin s ⊕ C) : f (e x) = g x := by simp [f]
  have hM : ((R.submatrix f id).submatrix e e) =
      fromBlocks (R.submatrix I J) (R.submatrix I (fun j : C ↦ j.val)) 0 1 := by
    ext a b
    simp only [submatrix_apply, hg,id_eq]
    cases a with
    | inl i => cases b <;> rfl
    | inr j =>
      cases b with
      | inl k =>
        change R (u j.val) (J k) = 0
        rw [hu,ite_eq_right (fun h ↦ j.property ⟨k,h.symm⟩)]
      | inr k =>
        change R (u j.val) k.val = (1 : Matrix C C ℝ) j k
        simp only [hu, Matrix.one_apply, Subtype.val_inj]
  refine ⟨f,?_⟩
  rw [← det_submatrix_equiv_self e, hM, det_fromBlocks_zero₂₁,det_one,mul_one]

theorem FullMinorBound.complete (h : FullMinorBound R d) (hd : 0 ≤ d)
    (hi : ∀ j, ∃ i, ∀ k, R i k = if j = k then 1 else 0) :
    SquareMinorBound R d := by
  intro s I J
  by_cases hj : Injective J
  · obtain ⟨f,he⟩ := completeMinor hi I J hj
    rw [he]
    exact h f
  rw [Function.Injective] at hj
  push Not at hj
  obtain ⟨i,j,he,hn⟩ := hj
  rw [det_zero_of_column_eq hn (fun k ↦ by simp [he]),abs_zero]
  exact hd

theorem SquareMinorBound.entry (h : SquareMinorBound R d) (i : ι) (j : Fin n) :
    |R i j| ≤ d := by
  simpa [det_fin_one] using h 1 (fun _ ↦ i) (fun _ ↦ j)

theorem fullMinorBound_of_rank [Fintype ι] {A : Matrix ι (Fin n) ℤ} {δ : ℕ}
    (hb : IP.RankMinors A δ) (hr : (overQ A).rank = n) :
    FullMinorBound (realMat A) δ := by
  intro I
  rw [← cast_orderedDet]
  have h := hb n hr.symm I id
  change (orderedDet A I).natAbs ≤ δ at h
  have h' : |orderedDet A I| ≤ (δ : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr h
  exact_mod_cast h'

/-- The determinant comparison after a change of basis. -/
theorem FullMinorBound.change_basis (h : FullMinorBound R d)
    (B : Matrix (Fin n) (Fin n) ℝ) (hb : B.det ≠ 0)
    (hs : SignedRows R (S * B)) : FullMinorBound S (d / |B.det|) := by
  intro I
  have b := h.select hs I
  have he : (S * B).submatrix I id = S.submatrix I id * B := by
    rw [submatrix_mul S B I id id bijective_id]
    rfl
  rw [he,det_mul,abs_mul] at b
  exact (le_div_iff₀ (abs_pos.mpr hb)).mpr b

/-- A signed row basis B plus any transformed signed rows S. This includes
all orders of minors even when the selected rows S omit the basis rows. -/
theorem FullMinorBound.tableau (h : FullMinorBound R d) (hd : 0 ≤ d)
    {B : Matrix (Fin n) (Fin n) ℝ} (hb : B.det ≠ 0)
    (hB : SignedRows R B) (hs : SignedRows R (S * B)) :
    SquareMinorBound S (d / |B.det|) := by
  let T := S.fromRows (1 : Matrix (Fin n) (Fin n) ℝ)
  have eq : T * B = (S * B).fromRows B := by
    unfold T
    rw [fromRows_mul,Matrix.one_mul]
  have ht : SignedRows R (T * B) := eq.symm ▸ hs.fromRows hB
  have hbound := (h.change_basis B hb ht).complete (div_nonneg hd (abs_nonneg _))
    (fun j ↦ ⟨Sum.inr j, fun k ↦ Matrix.one_apply⟩)
  exact hbound.select (fun i ↦ ⟨Sum.inl i, 1, abs_one, fun j ↦ (one_mul _).symm⟩)

end GroupOptimization.TrimodularIP
