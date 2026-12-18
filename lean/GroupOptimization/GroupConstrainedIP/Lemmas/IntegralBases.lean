import GroupOptimization.GroupConstrainedIP.Lemmas.ConformalExpansion

/-!
# Integral bases and normalized minors

A real subspace with integral representatives on every support has
an integral column basis. Its normalized maximal minors do not depend
on the chosen basis. Complementary minors of orthogonal bases satisfy
a common scale relation, including when either rank is zero.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.MinorBounds
open Circuits Polyhedra IP Matrix Finset Module

section

open Function Finset Module

variable {ι : Type} {U : Submodule ℝ (ι → ℝ)} {x y : ι → ℝ}

/-- Real realization of integer coordinates. -/
def realVec (v : ι → ℤ) : ι → ℝ := fun i ↦ v i

@[simp] theorem realVec_apply (v : ι → ℤ) (i : ι) : realVec v i = v i := rfl

@[simp] theorem realVec_zero : realVec (0 : ι → ℤ) = 0 := by ext; simp

theorem realVec_injective : Injective (realVec (ι := ι)) := by
  intro a b h
  ext i
  simpa using congrFun h i

@[simp] theorem realVec_eq_zero {v : ι → ℤ} : realVec v = 0 ↔ v = 0 := by
  rw [← realVec_zero, realVec_injective.eq_iff]

@[simp] theorem support_realVec (v : ι → ℤ) : support (realVec v) = support v := by
  ext i
  simp [mem_support]

/-- Inclusion-minimal nonempty support inside U, with no normalization. -/
structure Elementary (U : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) : Prop where
  ne : x ≠ 0
  mem : x ∈ U
  minimal : ∀ y ∈ U, y ≠ 0 → support y ⊆ support x → support y = support x

/-- A circuit has either orientation, and primitive integer coordinates. -/
structure Circuit [Fintype ι] (U : Submodule ℝ (ι → ℝ)) (g : ι → ℤ) : Prop where
  elementary : Elementary U (realVec g)
  primitive : univ.gcd (fun i ↦ (g i).natAbs) = 1

theorem exists_coord {M : Type} [Zero M] {w : ι → M} (hw : w ≠ 0) :
    ∃ i, w i ≠ 0 := by
  by_contra! h
  exact hw (funext h)

end

section

variable {ι κ : Type}
theorem realVec_mulVec [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    realVec (A *ᵥ v) = realMat A *ᵥ realVec v :=
  funext ((Int.castRingHom ℝ).map_mulVec A v)

/-- The real null space of an integer matrix. -/
def null [Fintype κ] (A : Matrix ι κ ℤ) :=
  LinearMap.ker (realMat A).mulVecLin

@[simp] theorem mem_null [Fintype κ] {A : Matrix ι κ ℤ} {v : κ → ℤ} :
    realVec v ∈ null A ↔ A *ᵥ v = 0 := by
  rw [null, LinearMap.mem_ker, mulVecLin_apply, ← realVec_mulVec, realVec_eq_zero]

end

section

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def normalizedMax (f : ι → ℕ) : ℕ := univ.sup f / univ.gcd f

theorem normalizedMax_scale (f : ι → ℕ) {a : ℕ} (ha : a ≠ 0) :
    normalizedMax (fun i ↦ a * f i) = normalizedMax f := by
  rw [normalizedMax, normalizedMax, ← Finset.mul_sup₀, Finset.gcd_mul_left,
    normalize_eq, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero ha)]

theorem max_content_mono {f : ι → ℕ} {g : κ → ℕ}
    (h : ∀ i, f i ≠ 0 → ∃ j, f i = g j) :
    univ.sup f ≤ univ.sup g ∧ univ.gcd g ∣ univ.gcd f := by
  constructor
  · refine Finset.sup_le fun i _ ↦ ?_
    by_cases hz : f i = 0
    · exact hz ▸ Nat.zero_le _
    obtain ⟨j, hj⟩ := h i hz
    exact hj.trans_le (Finset.le_sup (f := g) (mem_univ j))
  · refine Finset.dvd_gcd fun i _ ↦ ?_
    by_cases hz : f i = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨j, hj⟩ := h i hz
    rw [hj]
    exact gcd_dvd (mem_univ j)

/-- Only a correspondence between nonzero entries after scaling matters. -/
theorem normalizedMax_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    {f : ι → ℕ} {g : κ → ℕ}
    (h : ∀ i, f i ≠ 0 → ∃ j, a * f i = b * g j)
    (k : ∀ j, g j ≠ 0 → ∃ i, a * f i = b * g j) :
    normalizedMax f = normalizedMax g := by
  rw [← normalizedMax_scale f ha, ← normalizedMax_scale g hb]
  have lhs := max_content_mono (f := fun i ↦ a * f i) (g := fun j ↦ b * g j)
    fun i hi ↦ h i (right_ne_zero_of_mul hi)
  have rhs := max_content_mono (f := fun j ↦ b * g j) (g := fun i ↦ a * f i) (by
    intro j hj
    obtain ⟨i, hi⟩ := k j (right_ne_zero_of_mul hj)
    exact ⟨i, hi.symm⟩)
  unfold normalizedMax
  rw [le_antisymm lhs.1 rhs.1, Nat.dvd_antisymm rhs.2 lhs.2]

theorem content_ne_zero {f : ι → ℕ} (h : ∃ i, f i ≠ 0) : univ.gcd f ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  exact fun he ↦ hi (Finset.gcd_eq_zero_iff.mp he i (mem_univ _))

/-- An unnormalized entry is at most the common content times the ratio. -/
theorem entry_le (f : ι → ℕ) (i : ι) :
    f i ≤ univ.gcd f * normalizedMax f := by
  have hd : univ.gcd f ∣ univ.sup f := by
    classical
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup univ ⟨i, mem_univ _⟩ f
    rw [hj]
    exact gcd_dvd (mem_univ j)
  rw [normalizedMax, Nat.mul_div_cancel' hd]
  exact Finset.le_sup (f := f) (mem_univ i)

end

section

variable {K : Type}
theorem independent_iff_square {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Field K] (A : Matrix I J K) :
    LinearIndependent K A.col ↔ ∃ f : J → I, (A.submatrix f id).det ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨ι, g, hg, hspan, hlin⟩ := exists_linearIndependent' K A.row
    let _ := Fintype.ofFinite I
    let _ : Finite ι := Finite.of_injective g hg
    let _ := Fintype.ofFinite ι
    have hc : Fintype.card J = Fintype.card ι := by
      rw [← finrank_span_eq_card h, ← A.rank_eq_finrank_span_cols,
        A.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hlin]
    let e := Fintype.equivOfCardEq hc
    refine ⟨g ∘ e, ?_⟩
    have hrow : LinearIndependent K (A.submatrix (g ∘ e) id).row := hlin.comp e e.injective
    exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hrow)).ne_zero
  · rintro ⟨f, hf⟩
    have hc := linearIndependent_col_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hf))
    exact LinearIndependent.of_comp (LinearMap.funLeft K K f) hc

end

section

open Submodule Module Matrix

variable {ι : Type} [Fintype ι] {U : Submodule ℝ (ι → ℝ)} {r s : ℕ}

def integralVectors (U : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x ∈ U ∧ ∃ z, realVec z = x}

def Full (A : Matrix ι (Fin r) ℤ) : Prop := LinearIndependent ℝ (realMat A).col

/-- The determinants use ordered index lists. Repeated indices contribute zero. -/
def orderedDet (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) : ℤ :=
  (A.submatrix f id).det

def magn (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) : ℕ :=
  (orderedDet A f).natAbs

def height (A : Matrix ι (Fin r) ℤ) : ℕ := normalizedMax (magn A)

variable {A : Matrix ι (Fin r) ℤ} {B : Matrix ι (Fin s) ℤ}

omit [Fintype ι] in
theorem cast_orderedDet (A : Matrix ι (Fin r) ℤ) (f : Fin r → ι) :
    (orderedDet A f : ℝ) = ((realMat A).submatrix f id).det :=
  Int.cast_det _

theorem full_iff : Full A ↔ ∃ f, orderedDet A f ≠ 0 := by
  rw [Full, independent_iff_square]
  simp_rw [← cast_orderedDet, Int.cast_ne_zero]

omit [Fintype ι] in
theorem Full.dim (ha : Full A) : finrank ℝ (columns A) = r := by
  rw [columns, range_mulVecLin, finrank_span_eq_card ha, Fintype.card_fin]

omit [Fintype ι] in
/-- A nonsingular maximal minor has no row repetitions. -/
theorem injective_of_det {f : Fin r → ι} (h : orderedDet A f ≠ 0) : Function.Injective f := by
  have hh : ((realMat A).submatrix f id).det ≠ 0 := by rw [← cast_orderedDet]; exact_mod_cast h
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit] at hh
  exact Function.Injective.of_comp (show Function.Injective ((realMat A).row ∘ f) from hh.injective)

theorem Full.nonzero (h : Full A) : ∃ f, magn A f ≠ 0 := by
  obtain ⟨f, hf⟩ := full_iff.mp h
  exact ⟨f, Int.natAbs_ne_zero.mpr hf⟩

omit [Fintype ι] in
/-- If B takes values in the column space of A, factor it over the reals. -/
theorem factor (h : columns B ≤ columns A) :
    ∃ M : Matrix (Fin r) (Fin s) ℝ, realMat B = realMat A * M := by
  have ex : ∀ j, ∃ v, realMat A *ᵥ v = (realMat B).col j := by
    intro j
    apply h
    rw [columns, range_mulVecLin]
    exact subset_span ⟨j, rfl⟩
  choose v hv using ex
  refine ⟨fun i j ↦ v j i, ?_⟩
  ext i j
  exact (congrFun (hv j) i).symm

end

section

open Submodule
variable {n : ℕ} {U : Submodule ℝ (Vec ℝ n)}

theorem frame (h : Decomposition.RepresentsSupports U) :
    ∃ (r : ℕ) (A : Mat ℤ n r), Full A ∧ columns A = U := by
  have hs : span ℝ (integralVectors U) = U := by
    refine le_antisymm (span_le.mpr fun _ hx ↦ hx.1) ?_
    intro x hx
    obtain ⟨k,_,f,a,⟨hf,he⟩,_⟩ := Decomposition.real_expansion h x hx
    rw [he]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (subset_span ⟨(hf j).1.2.1,_,rfl⟩)
  classical
  obtain ⟨b, hb, he, hi⟩ := exists_linearIndependent ℝ (integralVectors U)
  let := hi.finite
  let := Fintype.ofFinite b
  let e := (Fintype.equivFin b).symm
  have hz : ∀ j, ∃ z, realVec z = (e j).val := fun j ↦ (hb (e j).property).2
  choose z hh using hz
  let A : Matrix (Fin n) (Fin (Fintype.card b)) ℤ := fun i j ↦ z j i
  have hc : (realMat A).col = Subtype.val ∘ e := funext hh
  refine ⟨_, A, ?_, ?_⟩
  · rw [Full, hc]
    exact hi.comp e e.injective
  · rw [columns, range_mulVecLin, hc, e.surjective.range_comp,
      Subtype.range_val, he, hs]

end

section

open Matrix Module

variable {ι : Type} [Fintype ι] {r s : ℕ} {U : Submodule ℝ (ι → ℝ)}
variable {A B : Matrix ι (Fin r) ℤ}

omit [Fintype ι] in
theorem cross_minors (hs : columns B ≤ columns A) (f g : Fin r → ι) :
    orderedDet B f * orderedDet A g = orderedDet A f * orderedDet B g := by
  obtain ⟨M, hM⟩ := factor hs
  have aux (j : Fin r → ι) :
      (orderedDet B j : ℝ) = orderedDet A j * M.det := by
    rw [cast_orderedDet, cast_orderedDet, hM, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id, det_mul]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, Int.cast_mul, aux, aux]
  ring

theorem same_height (ha : Full A) (hb : Full B) (hs : columns B = columns A) :
    height A = height B := by
  obtain ⟨f, hf⟩ := full_iff.mp ha
  obtain ⟨g, hg⟩ := full_iff.mp hb
  have hne : orderedDet B f ≠ 0 := by
    intro hz
    exact mul_ne_zero hf hg ((cross_minors hs.le f g).symm.trans (by rw [hz, zero_mul]))
  have aux (j : Fin r → ι) : magn B f * magn A j = magn A f * magn B j := by
    simpa only [magn, Int.natAbs_mul] using congrArg Int.natAbs (cross_minors hs.le f j)
  exact normalizedMax_eq (Int.natAbs_ne_zero.mpr hne) (Int.natAbs_ne_zero.mpr hf)
    (fun j _ ↦ ⟨j, aux j⟩) (fun j _ ↦ ⟨j, aux j⟩)

/-- Characterize the normalized minor bound by all integral column bases. -/
def heights (U : Submodule ℝ (ι → ℝ)) : Set ℕ :=
  {h | ∃ (k : ℕ) (M : Matrix ι (Fin k) ℤ), Full M ∧ columns M = U ∧ height M = h}

theorem Full.heights_eq (ha : Full A) : heights (columns A) = {height A} := by
  ext n
  constructor
  · rintro ⟨k, M, hm, hs, rfl⟩
    have hdim : k = r := by rw [← hm.dim, hs, ha.dim]
    subst k
    exact (same_height ha hm hs).symm
  · rintro rfl
    exact ⟨r, A, ha, rfl, rfl⟩


theorem Full.mu_eq (ha : Full A) : μ (columns A) = height A := by
  have eq : {h | ∃ (k : ℕ) (M : Matrix ι (Fin k) ℤ), Full M ∧ columns M = columns A ∧
      h = height M} = heights (columns A) := by
    ext h
    simp only [heights,Set.mem_ofPred_eq]
    exact exists_congr fun k ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ eq_comm
  change sSup _ = _
  exact (congrArg sSup (eq.trans ha.heights_eq)).trans (csSup_singleton _)

end

section

open Matrix Function

variable {ι κ : Type} {r s : ℕ}

abbrev Split (ι : Type) (r s : ℕ) := (Fin r ⊕ Fin s) ≃ ι

def left (e : Split ι r s) : Fin r → ι := e ∘ Sum.inl
def right (e : Split ι r s) : Fin s → ι := e ∘ Sum.inr

theorem extend_left [Fintype ι] (h : r + s = Fintype.card ι) {f : Fin r → ι}
    (hf : Injective f) : ∃ e : Split ι r s, left e = f := by
  classical
  let a := Equiv.ofInjective f hf
  have hc : Fintype.card (Fin s) = Fintype.card ((Set.range f)ᶜ : Set ι) := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr a, Fintype.card_fin,
      Fintype.card_fin]
    omega
  let b := Fintype.equivOfCardEq hc
  exact ⟨(Equiv.sumCongr a b).trans (Equiv.Set.sumCompl (Set.range f)), rfl⟩

theorem extend_right [Fintype ι] (h : r + s = Fintype.card ι) {g : Fin s → ι}
    (hg : Injective g) : ∃ e : Split ι r s, right e = g := by
  obtain ⟨e, he⟩ := extend_left (Nat.add_comm s r |>.trans h) hg
  exact ⟨(Equiv.sumComm _ _).trans e, he⟩

/-- A separate row order can be used in each factor. -/
theorem det_pair [Fintype ι] [Fintype κ] [DecidableEq κ] (M N : Matrix ι κ ℤ)
    (e f : κ ≃ ι) :
    (M.submatrix e id).det.natAbs * (N.submatrix f id).det.natAbs =
      (Mᵀ * N).det.natAbs := by
  let σ := e.trans f.symm
  have hperm : (N.submatrix e id).det.natAbs = (N.submatrix f id).det.natAbs := by
    have he : N.submatrix e id = (N.submatrix f id).submatrix σ id := by
      ext i j
      simp [σ]
    rw [he, det_permute, Int.natAbs_mul, Int.cast_id, Int.natAbs_of_isUnit
      (Equiv.Perm.sign σ).isUnit, one_mul]
  have hp : Mᵀ * N = (M.submatrix e id)ᵀ * N.submatrix e id := by
    rw [transpose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective, submatrix_id_id]
  rw [hp, det_mul, det_transpose, Int.natAbs_mul, hperm]

section Coordinate

variable [DecidableEq ι]

def coord (f : κ → ι) : Matrix ι κ ℤ := (1 : Matrix ι ι ℤ).submatrix id f

theorem coord_left [Fintype ι] (f : κ → ι) (B : Matrix ι (Fin s) ℤ) :
    (coord f)ᵀ * B = B.submatrix f id := by
  rw [coord, transpose_submatrix, transpose_one]
  exact ((submatrix_mul (1 : Matrix ι ι ℤ) B f id id Function.bijective_id).symm.trans
    (by rw [Matrix.one_mul]))

theorem coord_right [Fintype ι] (f : κ → ι) (A : Matrix ι (Fin r) ℤ) :
    Aᵀ * coord f = (A.submatrix f id)ᵀ := by
  rw [← coord_left, transpose_mul, transpose_transpose]

theorem first_det (A : Matrix ι (Fin r) ℤ) (e : Split ι r s) :
    ((A.fromCols (coord (right e))).submatrix e id).det = orderedDet A (left e) := by
  have he : (A.fromCols (coord (right e))).submatrix e id =
      fromBlocks (A.submatrix (left e) id) 0 (A.submatrix (right e) id)
        (1 : Matrix (Fin s) (Fin s) ℤ) := by
    ext (i|i) (j|j) <;> simp [left, right, coord, Matrix.one_apply, e.injective.eq_iff]
  rw [he, det_fromBlocks_zero₁₂, det_one, mul_one]
  rfl

theorem second_det (B : Matrix ι (Fin s) ℤ) (e : Split ι r s) :
    (((coord (left e)).fromCols B).submatrix e id).det = orderedDet B (right e) := by
  have he : ((coord (left e)).fromCols B).submatrix e id =
      fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) (B.submatrix (left e) id) 0
        (B.submatrix (right e) id) := by
    ext (i|i) (j|j) <;> simp [left, right, coord, Matrix.one_apply, e.injective.eq_iff]
  rw [he, det_fromBlocks_zero₂₁, det_one, one_mul]
  rfl

end Coordinate

theorem complementary [Fintype ι] {A : Matrix ι (Fin r) ℤ} {B : Matrix ι (Fin s) ℤ}
    (h : Aᵀ * B = 0) (e f : Split ι r s) :
    magn A (left e) * magn B (right f) = magn A (left f) * magn B (right e) := by
  classical
  have he := det_pair (A.fromCols (coord (right e))) ((coord (left f)).fromCols B) e f
  rw [first_det, second_det, transpose_fromCols, fromRows_mul_fromCols, h, coord_left (right e) B,
    coord_right, det_fromBlocks_zero₁₂, det_transpose, Int.natAbs_mul] at he
  exact he

end

section

open Matrix Module

variable {ι : Type} [Fintype ι] {r s : ℕ}
variable {A : Matrix ι (Fin r) ℤ} {B : Matrix ι (Fin s) ℤ}
variable {U : Submodule ℝ (ι → ℝ)}

/-- Orthogonal complement for the coordinate pairing. -/
def orth (U : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∀ y ∈ U, x ⬝ᵥ y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    rw [add_dotProduct, hx z hz, hy z hz, add_zero]
  smul_mem' := by
    intro a x hx y hy
    rw [smul_dotProduct, hx y hy, smul_zero]

theorem orth_columns (A : Matrix ι (Fin r) ℤ) : orth (columns A) = null Aᵀ := by
  ext x
  change (∀ y ∈ columns A, x ⬝ᵥ y = 0) ↔ (realMat A)ᵀ *ᵥ x = 0
  rw [mulVec_transpose]
  constructor
  · intro h
    ext i
    apply h
    rw [columns, range_mulVecLin]
    exact Submodule.subset_span ⟨i, rfl⟩
  · rintro h _ ⟨z, rfl⟩
    rw [mulVecLin_apply, dotProduct_mulVec, h, zero_dotProduct]

theorem orth_dim (A : Matrix ι (Fin r) ℤ) :
    finrank ℝ (columns A) + finrank ℝ (orth (columns A)) = Fintype.card ι := by
  classical
  rw [orth_columns]
  change (realMat A).rank + finrank ℝ (LinearMap.ker (realMat A)ᵀ.mulVecLin) = _
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi]

theorem orth_mul (h : columns B ≤ orth (columns A)) : Aᵀ * B = 0 := by
  ext i j
  have hb : (realMat B).col j ∈ columns B := by
    rw [columns, range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hc : realVec (B.col j) ∈ null Aᵀ := orth_columns A ▸ h hb
  exact congrFun (mem_null.mp hc) i

end

section

open Matrix

variable {ι : Type} [Fintype ι] {r s : ℕ}
variable {A : Matrix ι (Fin r) ℤ} {B : Matrix ι (Fin s) ℤ}
variable {U : Submodule ℝ (ι → ℝ)}

theorem orth_height (ha : Full A) (hb : Full B) (h : columns B = orth (columns A)) :
    height A = height B := by
  have hd := orth_dim A
  rw [ha.dim, ← h, hb.dim] at hd
  have hp := orth_mul h.le
  obtain ⟨i, hi⟩ := ha.nonzero
  obtain ⟨j, hj⟩ := hb.nonzero
  have exA (i : Fin r → ι) (hi : magn A i ≠ 0) : ∃ e : Split ι r s, left e = i :=
    extend_left hd (injective_of_det (Int.natAbs_ne_zero.mp hi))
  have exB (j : Fin s → ι) (hj : magn B j ≠ 0) : ∃ e : Split ι r s, right e = j :=
    extend_right hd (injective_of_det (Int.natAbs_ne_zero.mp hj))
  obtain ⟨e, rfl⟩ := exA i hi
  obtain ⟨f, rfl⟩ := exB j hj
  have hne : magn B (right e) ≠ 0 :=
    right_ne_zero_of_mul ((complementary hp e f) ▸ mul_ne_zero hi hj)
  have aux (w : Split ι r s) :
      magn B (right e) * magn A (left w) = magn A (left e) * magn B (right w) := by
    rw [mul_comm, complementary hp w e]
  refine normalizedMax_eq hne hi ?_ ?_
  · intro k hk
    obtain ⟨w, rfl⟩ := exA k hk
    exact ⟨right w, aux w⟩
  · intro k hk
    obtain ⟨w, rfl⟩ := exB k hk
    exact ⟨left w, aux w⟩

end

end GroupOptimization.GroupConstrainedIP.MinorBounds

namespace GroupOptimization.GroupConstrainedIP.Decomposition
open Matrix Polyhedra IP

theorem RepresentsSupports.rational {n : ℕ} {U : Submodule ℝ (Vec ℝ n)}
    (h : RepresentsSupports U) : RationalSpace U := by
  obtain ⟨r,A,_,he⟩ := MinorBounds.frame h
  exact ⟨r,A,he.symm⟩

end GroupOptimization.GroupConstrainedIP.Decomposition
