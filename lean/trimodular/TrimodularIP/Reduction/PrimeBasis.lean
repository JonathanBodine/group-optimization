import Mathlib

/-!
# The prime-index change of basis

The same single congruence is needed in Proposition 2.3, Step 1, and
Lemma 3.2(b). We use the paper's matrix W without permuting the pivot to
the first position. The determinant calculation for W also proves the
index claim, bypassing a separate rank computation over the residue field.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PrimeBasis

open Matrix Finset

variable {n : ℕ} {p : ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
  {H h : Fin n → ℤ} {i : Fin n}

/-- The columns are p eᵢ and eⱼ − hⱼ eᵢ, for j ≠ i and hᵢ = 1. -/
def W (p : ℤ) (h : Fin n → ℤ) (i : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  (1 : Matrix (Fin n) (Fin n) ℤ).updateRow i (Pi.single i (p + 1) - h)

theorem det_W (hi : h i = 1) : (W p h i).det = p := by
  rw [W,← cramer_transpose_apply,transpose_one,cramer_eq_adjugate_mulVec,
    adjugate_one,one_mulVec]
  simp [hi]

theorem action (p : ℤ) (h x : Fin n → ℤ) (i : Fin n) :
    W p h i *ᵥ x = x + Pi.single i (p * x i - h ⬝ᵥ x) := by
  ext j
  by_cases hj : j = i
  · subst j
    change (W p h i) i ⬝ᵥ x = _
    rw [W,updateRow_self,sub_dotProduct,single_dotProduct]
    simp
    ring
  have hr : W p h i j = (1 : Matrix (Fin n) (Fin n) ℤ) j := by
    ext k
    simp [W,hj]
  change (W p h i) j ⬝ᵥ x = _
  rw [hr]
  change ((1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ x) j = _
  simp [hj]

theorem image_W (hi : h i = 1) (x : Fin n → ℤ) :
    (∃ y, W p h i *ᵥ y = x) ↔ p ∣ h ⬝ᵥ x := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [action,dotProduct_add,dotProduct_single,hi,one_mul,add_sub_cancel]
    exact dvd_mul_right _ _
  · rintro ⟨d,hd⟩
    refine ⟨x + Pi.single i (d - x i), ?_⟩
    rw [action,dotProduct_add,dotProduct_single,hi,one_mul,hd]
    ext j
    by_cases hj : j = i
    · subst j
      simp
    simp [hj]

theorem normalize (hp : p = 2 ∨ p = 3) (hi : ¬ p ∣ H i) :
    ∃ h : Fin n → ℤ, h i = 1 ∧ (∀ j, 0 ≤ h j ∧ h j < p) ∧
      ∀ x, (p ∣ h ⬝ᵥ x ↔ p ∣ H ⬝ᵥ x) := by
  have hp0 : 0 < p := by omega
  have hsign : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ (a * H i) % p = 1 := by
    by_cases h1 : H i % p = 1
    · exact ⟨1,.inl rfl,by simpa using h1⟩
    refine ⟨-1,.inr rfl,?_⟩
    rw [neg_one_mul]
    rcases hp with rfl|rfl <;> omega
  obtain ⟨a,ha,he⟩ := hsign
  refine ⟨fun j ↦ (a * H j) % p, he,
    fun j ↦ ⟨Int.emod_nonneg _ hp0.ne',Int.emod_lt_of_pos _ hp0⟩, fun x ↦ ?_⟩
  have hq : (fun j ↦ (a * H j) % p) ⬝ᵥ x ≡ a * (H ⬝ᵥ x) [ZMOD p] := by
    simp only [dotProduct,mul_sum,← mul_assoc]
    exact Int.ModEq.sum fun j _ ↦ (Int.mod_modEq _ _).mul_right _
  rw [hq.dvd_iff]
  rcases ha with rfl|rfl <;> simp

/-- A nonzero modular row that kills B cuts out precisely the column lattice.
The right factor C has integral inverse, so this construction already returns
the unimodular change of variables used in the reduction. -/
theorem factor (hp : p = 2 ∨ p = 3) (hd : |B.det| = p)
    (hi : h i = 1) (hk : ∀ x, p ∣ h ⬝ᵥ (B *ᵥ x)) :
    ∃ C : Matrix (Fin n) (Fin n) ℤ, IsUnit C.det ∧ W p h i * C = B := by
  have hcol (j : Fin n) : p ∣ h ⬝ᵥ B.col j := by
    simpa using hk (Pi.single j 1)
  choose c hc using fun j ↦ (image_W hi _).mpr (hcol j)
  let C := of fun i j ↦ c j i
  have he : W p h i * C = B := by ext a b; exact congrFun (hc b) a
  refine ⟨C,?_,he⟩
  rw [← he,det_mul,det_W hi,abs_mul, abs_of_pos (by omega : 0 < p)] at hd
  have hu : |C.det| = 1 := mul_left_cancel₀ (by omega : p ≠ 0) (by simpa using hd)
  rw [Int.isUnit_iff]
  exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hu

theorem lattice (hp : p = 2 ∨ p = 3) (hd : |B.det| = p)
    (hne : ∃ i, ¬ p ∣ H i) (hk : ∀ x, p ∣ H ⬝ᵥ (B *ᵥ x)) (u : Fin n → ℤ) :
    (∃ x, B *ᵥ x = u) ↔ p ∣ H ⬝ᵥ u := by
  constructor
  · rintro ⟨x,rfl⟩
    exact hk x
  intro hu
  obtain ⟨i,hi⟩ := hne
  obtain ⟨h,hh,_,he⟩ := normalize hp hi
  obtain ⟨C,hC,hB⟩ := factor hp hd hh (fun x ↦ (he _).mpr (hk x))
  obtain ⟨y,hy⟩ := (image_W hh _).mpr ((he u).mpr hu)
  refine ⟨C⁻¹ *ᵥ y,?_⟩
  rw [mulVec_mulVec,← hB,Matrix.mul_assoc,mul_nonsing_inv _ hC,mul_one,hy]

/-- At least one row of the signed adjugate is nonzero modulo p. -/
theorem adjugate_row (hp : p = 2 ∨ p = 3) (hd : |B.det| = p) :
    ∃ i j, ¬ p ∣ B.adjugate i j := by
  by_contra! ha
  have hz : B.det ≠ 0 := abs_pos.mp (by omega)
  have hdiv (i j) : B.det ∣ B.adjugate i j := by
    rw [← abs_dvd,hd]
    exact ha i j
  choose c hc using hdiv
  let C := of c
  have he : B.adjugate = B.det • C := by ext i j; exact hc i j
  have prod : B * C = 1 := by
    have e := B.mul_adjugate
    rw [he, Matrix.mul_smul] at e
    ext i j
    exact mul_left_cancel₀ hz (congrArg (fun A ↦ A i j) e)
  have hu : IsUnit B.det := isUnit_of_mul_isUnit_left
    (show IsUnit (B.det * C.det) by rw [← det_mul,prod,det_one]; exact isUnit_one)
  rcases Int.isUnit_iff.mp hu with h|h <;> simp [h] at hd <;> omega

theorem adjugate_kills (hd : |B.det| = p) (i : Fin n) (x : Fin n → ℤ) :
    p ∣ B.adjugate i ⬝ᵥ (B *ᵥ x) := by
  change p ∣ (B.adjugate *ᵥ B *ᵥ x) i
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,
    ← hd, abs_dvd]
  exact dvd_mul_right _ _

/-- The change of basis for p = 2, 3. Choosing a row of the adjugate
instead of its negative gives the same normalized congruence. -/
theorem small_basis (hp : p = 2 ∨ p = 3) (hd : |B.det| = p) :
    ∃ (U : Matrix (Fin n) (Fin n) ℤ) (h : Fin n → ℤ) (i : Fin n),
      IsUnit U.det ∧ B * U = W p h i ∧ h i = 1 ∧ (∀ j, 0 ≤ h j ∧ h j < p) := by
  obtain ⟨a,i,hai⟩ := adjugate_row hp hd
  obtain ⟨h,hi,hb,he⟩ := normalize (H := B.adjugate a) hp hai
  obtain ⟨C,hC,hB⟩ := factor hp hd hi (fun x ↦ (he _).mpr (adjugate_kills hd a x))
  refine ⟨C⁻¹,h,i,?_,?_,hi,hb⟩
  · refine isUnit_of_mul_isUnit_left (show IsUnit (C⁻¹.det * C.det) from ?_)
    rw [← det_mul,nonsing_inv_mul _ hC,det_one]
    exact isUnit_one
  rw [← hB,Matrix.mul_assoc,mul_nonsing_inv _ hC,mul_one]

/-- A nontrivial residue character kills no vector outside the lattice. -/
theorem detects (hp : p = 2 ∨ p = 3) (hd : |B.det| = p)
    (u : Fin n → ℤ) (hu : ¬ ∃ x, B *ᵥ x = u) :
    ∃ H : Fin n → ℤ, (∀ x, p ∣ H ⬝ᵥ (B *ᵥ x)) ∧ ¬ p ∣ H ⬝ᵥ u := by
  obtain ⟨a,j,hj⟩ := adjugate_row hp hd
  exact ⟨B.adjugate a,adjugate_kills hd a,
    mt (lattice (H := B.adjugate a) hp hd ⟨j,hj⟩ (adjugate_kills hd a) u).mpr hu⟩

/-- Any two modular rows taking the value 1 on u agree on every vector.
This is the common-residue assertion used in Lemma 3.2(c). -/
theorem agree (hp : p = 2 ∨ p = 3) (hd : |B.det| = p)
    (u : Fin n → ℤ) (hk : ∀ x, p ∣ H ⬝ᵥ (B *ᵥ x)) (hk' : ∀ x, p ∣ h ⬝ᵥ (B *ᵥ x))
    (hu : H ⬝ᵥ u ≡ 1 [ZMOD p]) (hu' : h ⬝ᵥ u ≡ 1 [ZMOD p]) (x : Fin n → ℤ) :
    H ⬝ᵥ x ≡ h ⬝ᵥ x [ZMOD p] := by
  have hn : ∃ i, ¬ p ∣ H i := by
    by_contra! he
    have hdiv : p ∣ H ⬝ᵥ u := dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (he j) (u j)
    have h1 := hu.dvd_iff.mp hdiv
    rcases hp with rfl|rfl <;> omega
  have hin : p ∣ H ⬝ᵥ (x - (H ⬝ᵥ x) • u) := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact Int.modEq_iff_dvd.mp ((hu.mul_left _).trans (by rw [mul_one]))
  obtain ⟨y,hy⟩ := (lattice hp hd hn hk _).mpr hin
  have hz := hk' y
  rw [hy,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hz
  have h1 := hu'.mul_left (H ⬝ᵥ x)
  rw [mul_one] at h1
  exact h1.symm.trans (Int.modEq_iff_dvd.mpr hz)

end GroupOptimization.TrimodularIP.PrimeBasis
