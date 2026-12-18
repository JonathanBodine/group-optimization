import GroupOptimization.LP.RationalPolyhedra
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace GroupOptimization.Polyhedra

open Matrix
open scoped BigOperators Matrix

theorem latticeIndex : LatticeIndex := by
  intro n B hB
  let e := LinearEquiv.ofInjective B.mulVecLin (B.mulVec_injective_of_det_ne_zero hB)
  have h := Submodule.natAbs_det_equiv (LinearMap.range B.mulVecLin) e
  change (LinearMap.det (Matrix.toLin' B)).natAbs = _ at h
  rw [LinearMap.det_toLin'] at h
  exact ⟨Nat.finite_of_card_ne_zero (h ▸ Int.natAbs_ne_zero.mpr hB), h.symm⟩

theorem tu_fromRows {m n r : ℕ} {A : Mat ℤ m n} (hA : TotallyUnimodular A)
    {U : Mat ℤ r n} (hU : UnitRows U) : TotallyUnimodular (A.fromRows U) := by
  apply hA.fromRows_unitlike
  intro hn i
  obtain h | ⟨j, s, h⟩ := hU i
  · exact ⟨hn.some, 0, by simpa using h⟩
  · obtain hs | hs := Int.isUnit_iff.mp s.isUnit
    · exact ⟨j, 1, by simpa [hs] using h⟩
    · exact ⟨j, -1, by simpa [hs] using h⟩

theorem tu_fromCols {m n c : ℕ} {A : Mat ℤ m n} (hA : TotallyUnimodular A)
    {U : Mat ℤ m c} (hU : UnitRows U.transpose) : TotallyUnimodular (A.fromCols U) := by
  apply (transpose_isTotallyUnimodular_iff _).mp
  rw [transpose_fromCols]
  exact tu_fromRows hA.transpose hU

theorem sign_iff_abs_le (a : ℤ) : a ∈ Set.range SignType.cast ↔ |a| ≤ 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> decide
  · intro h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    have ht : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    rcases ht with rfl | rfl | rfl
    · exact ⟨-1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Taking a Schur complement in a TU matrix preserves TU at any unit determinant block. -/
theorem tu_schur {I J H : Type} [Fintype H] [DecidableEq H]
    (A : Matrix H H ℤ) (B : Matrix H J ℤ) (C : Matrix I H ℤ) (D : Matrix I J ℤ)
    (h : TotallyUnimodular (fromBlocks A B C D)) (hu : IsUnit A.det) :
    TotallyUnimodular (D - C * A⁻¹ * B) := by
  classical
  let := A.invertibleOfIsUnitDet hu
  intro k f g _ _
  let B' := B.submatrix id g
  let C' := C.submatrix f id
  let D' := D.submatrix f g
  have hblock : fromBlocks A B' C' D' =
      (fromBlocks A B C D).submatrix (Sum.map id f) (Sum.map id g) := by
    ext (i | i) (j | j) <;> rfl
  have hm := (isTotallyUnimodular_iff_fintype _).mp h (H ⊕ Fin k) (Sum.map id f) (Sum.map id g)
  rw [← hblock] at hm
  have heq : (D - C * A⁻¹ * B).submatrix f g = D' - C' * A⁻¹ * B' := by
    ext i j
    rfl
  rw [heq, sign_iff_abs_le]
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, sign_iff_abs_le, abs_mul] at hm
  rcases Int.isUnit_iff.mp hu with hA | hA <;> simpa [hA] using hm

/-- Coordinates in a unimodular column basis of a TU matrix remain TU. -/
theorem tu_basis_coordinates {I J : Type} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℤ) (N : Matrix I J ℤ)
    (h : TotallyUnimodular (B.fromCols N)) (hu : IsUnit B.det) :
    TotallyUnimodular (B⁻¹ * N) := by
  classical
  let C : Matrix I I ℤ := -1
  have hwhole : TotallyUnimodular (fromBlocks B N C 0) := by
    apply (h.fromRows_unitlike (B := C.fromCols 0))
    intro _ i
    refine ⟨Sum.inl i, -1, ?_⟩
    ext (j | j)
    · by_cases he : i = j <;> simp [C, Pi.single_apply, he, eq_comm]
    · simp
  have hs := tu_schur B N C 0 hwhole hu
  simpa [C] using hs

theorem tu_pivot {m n : ℕ} {A : Mat ℤ m n} (hA : TotallyUnimodular A)
    (r : Fin m) (c : Fin n) (he : |A r c| = 1) : TotallyUnimodular (pivot A r c) := by
  classical
  let U : Mat ℤ 1 n := fun _ ↦ Pi.single c (-1)
  let V : Matrix (Fin m ⊕ Fin 1) (Fin 1) ℤ :=
    fun i _ ↦ (Pi.single (Sum.inl r) (-1) : Fin m ⊕ Fin 1 → ℤ) i
  let X := (A.fromRows U).fromCols V
  have hU : TotallyUnimodular (A.fromRows U) := tu_fromRows hA
    (fun _ ↦ Or.inr ⟨c, -1, rfl⟩)
  have hX : TotallyUnimodular X := by
    apply (transpose_isTotallyUnimodular_iff _).mp
    change TotallyUnimodular ((A.fromRows U).fromCols V).transpose
    rw [transpose_fromCols]
    exact hU.transpose.fromRows_unitlike (fun _ _ ↦ ⟨Sum.inl r, -1, rfl⟩)
  let E : Mat ℤ 1 1 := fun _ _ ↦ A r c
  let B : Mat ℤ 1 n := fun _ j ↦ if j = c then -1 else A r j
  let C : Mat ℤ m 1 := fun i _ ↦ if i = r then -1 else A i c
  let D : Mat ℤ m n := fun i j ↦ if i = r ∨ j = c then 0 else A i j
  let f : Fin 1 ⊕ Fin m → Fin m ⊕ Fin 1 :=
    Sum.elim (fun _ ↦ .inl r) (fun i ↦ if i = r then .inr 0 else .inl i)
  let g : Fin 1 ⊕ Fin n → Fin n ⊕ Fin 1 :=
    Sum.elim (fun _ ↦ .inl c) (fun j ↦ if j = c then .inr 0 else .inl j)
  have hblock : fromBlocks E B C D = X.submatrix f g := by
    ext (i | i) (j | j)
    · rfl
    · by_cases hj : j = c <;> simp [fromBlocks, fromCols, fromRows, X, V, f, g, B, hj, Sum.elim]
    · by_cases hi : i = r <;> simp [fromBlocks, fromCols, fromRows, X, U, f, g, C, hi, Sum.elim]
    · by_cases hi : i = r <;> by_cases hj : j = c <;>
        simp [fromBlocks, fromCols, fromRows, X, U, V, f, g, D, hi, hj, Sum.elim, Pi.single_apply]
  have hs : A r c = 1 ∨ A r c = -1 := by
    by_cases hn : 0 ≤ A r c
    · exact Or.inl (by simpa [abs_of_nonneg hn] using he)
    · right
      rw [abs_of_neg (lt_of_not_ge hn)] at he
      omega
  have hinv : E⁻¹ = E := by
    apply inv_eq_left_inv
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases hs with ha | ha <;> simp [E, ha, Subsingleton.elim i j]
  have hu : IsUnit E.det := by rw [det_fin_one, Int.isUnit_iff]; exact hs
  have hp := tu_schur E B C D (hblock ▸ hX.submatrix f g) hu
  rw [hinv] at hp
  convert hp using 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
  by_cases hi : i = r <;> by_cases hj : j = c <;>
    simp [pivot, E, B, C, D, hi, hj, mul_comm, mul_left_comm]

theorem tu_signs {I J : Type} {A : Matrix I J ℤ} (hA : TotallyUnimodular A)
    (s : I → ℤˣ) (t : J → ℤˣ) :
    TotallyUnimodular (fun i j ↦ (s i : ℤ) * A i j * (t j : ℤ)) := by
  intro k f g hf hg
  let B := A.submatrix f g
  let C := Matrix.of fun i j ↦ (s (f i) : ℤ) * B i j
  have he : Matrix.submatrix (fun i j ↦ (s i : ℤ) * A i j * (t j : ℤ)) f g =
      Matrix.of fun i j ↦ (t (g j) : ℤ) * C i j := by
    ext i j
    exact mul_comm _ _
  rw [he, sign_iff_abs_le, det_mul_row, abs_mul]
  change _ * |(Matrix.of fun i j ↦ (s (f i) : ℤ) * B i j).det| ≤ _
  rw [det_mul_column, abs_mul]
  have hs : |∏ i, (s (f i) : ℤ)| = 1 := by
    simpa using abs_unit_intCast (α := ℤ) (∏ i, s (f i))
  have ht : |∏ j, (t (g j) : ℤ)| = 1 := by
    simpa using abs_unit_intCast (α := ℤ) (∏ j, t (g j))
  simpa [hs, ht] using (sign_iff_abs_le _).mp (hA k f g hf hg)

/-- A nonzero permutation term matches the row and column partitions of the minor.
Reindexing by this matching leaves two square diagonal blocks. -/
theorem tu_block_diagonal {I J H K : Type} {A : Matrix I J ℤ} {B : Matrix H K ℤ}
    (hA : TotallyUnimodular A) (hB : TotallyUnimodular B) :
    TotallyUnimodular (fromBlocks A 0 0 B) := by
  classical
  intro k f g _ _
  let M := (fromBlocks A 0 0 B).submatrix f g
  change M.det ∈ _
  by_cases hd : M.det = 0
  · exact ⟨0, hd.symm⟩
  have hperm : ∃ σ : Equiv.Perm (Fin k), ∀ i, M (σ i) i ≠ 0 := by
    by_contra! hn
    apply hd
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨i, hi⟩ := hn σ
    have hz : ∏ j, M (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hz, smul_zero]
  obtain ⟨σ, hσ⟩ := hperm
  let p (i : Fin k) := ∃ a b, f (σ i) = Sum.inl a ∧ g i = Sum.inl b
  have hright (i : {i // ¬p i}) : ∃ a b, f (σ i) = Sum.inr a ∧ g i = Sum.inr b := by
    have hne := hσ i
    have hn := i.property
    dsimp [M, p] at hn hne
    cases hf : f (σ i) <;> cases hg : g i <;> simp_all
  choose fl gl hfl hgl using fun i : {i // p i} ↦ i.property
  choose fr gr hfr hgr using hright
  let e := Equiv.sumCompl p
  have hsub : M.submatrix (e.trans σ) e = fromBlocks (A.submatrix fl gl) 0 0 (B.submatrix fr gr) := by
    ext (i | i) (j | j) <;>
      simp [e, M, hfl, hgl, hfr, hgr]
  have ha := (sign_iff_abs_le _).mp ((isTotallyUnimodular_iff_fintype _).mp hA _ fl gl)
  have hb := (sign_iff_abs_le _).mp ((isTotallyUnimodular_iff_fintype _).mp hB _ fr gr)
  rw [sign_iff_abs_le, ← abs_det_submatrix_equiv_equiv (e.trans σ) e M, hsub,
    det_fromBlocks_zero₂₁, abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem tuClosure : TUClosure :=
  fun _ _ _ hA ↦ ⟨fun _ _ f g ↦ hA.submatrix f g, hA.transpose, tu_signs hA, tu_pivot hA,
    fun _ _ ↦ tu_fromRows hA, fun _ _ ↦ tu_fromCols hA, fun _ _ _ ↦ tu_block_diagonal hA⟩

section Integrality

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}

private theorem det_unit_of_tu {I : Type} [Fintype I] [DecidableEq I] {B : Matrix I I ℤ}
    (h : TotallyUnimodular B) (hn : B.det ≠ 0) : IsUnit B.det := by
  have hs := (isTotallyUnimodular_iff_fintype _).mp h I id id
  rw [submatrix_id_id, sign_iff_abs_le, abs_le] at hs
  exact Int.isUnit_iff.mpr (by omega)

private theorem integral_vertices {A : Mat ℤ m n} (hA : TotallyUnimodular A) (b : Vec ℤ m) :
    (feasible (A.map (Int.castRingHom K)) (intVec K b)).extremePoints K ⊆ Set.range (intVec K) := by
  intro x hx
  let φ := Int.castRingHom K
  obtain ⟨_, r, hr, ht⟩ := ((facesAndVertices (A.map φ) (intVec K b)).2.2 x).mp hx
  let B := A.submatrix r id
  have hm : B.map φ = (A.map φ).submatrix r id := rfl
  have hdet : φ B.det ≠ 0 := by rw [φ.map_det]; exact hr
  have hu := det_unit_of_tu (hA.submatrix r id) (fun h ↦ hdet (h ▸ φ.map_zero))
  refine ⟨B⁻¹ *ᵥ (b ∘ r), (B.map φ).mulVec_injective_of_det_ne_zero (hm ▸ hr) ?_⟩
  ext i
  change (B.map φ *ᵥ (φ ∘ (B⁻¹ *ᵥ (b ∘ r)))) i = ((A.map φ) *ᵥ x) (r i)
  rw [← φ.map_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, ht]
  rfl

private abbrev BoxRows (m n : ℕ) := (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n)

private def boxMatrix (A : Mat ℤ m n) : Matrix (BoxRows m n) (Fin n) ℤ :=
  (A.fromRows (-A)).fromRows ((1 : Mat ℤ n n).fromRows (-1 : Mat ℤ n n))

private def boxBounds (a b : Vec ℤ m) (l u : Vec ℤ n) : BoxRows m n → ℤ :=
  Sum.elim (Sum.elim b (-a)) (Sum.elim u (-l))

private theorem box_as_feasible (A : Mat ℤ m n) (a b : Vec ℤ m) (l u : Vec ℤ n) :
    boundedActivities (K := K) A a b l u =
      feasible ((finiteRows (boxMatrix A)).map (Int.castRingHom K)) (intVec K (finiteRhs (boxBounds a b l u))) := by
  let φ := Int.castRingHom K
  have hm : (boxMatrix A).map φ =
      ((A.map φ).fromRows (-A.map φ)).fromRows ((1 : Mat K n n).fromRows (-1 : Mat K n n)) := by
    ext ((i | i) | (i | i)) j <;> simp [boxMatrix, Matrix.map_apply, φ, Matrix.one_apply] <;> split_ifs <;> simp
  ext x
  change _ ↔ x ∈ feasible (finiteRows ((boxMatrix A).map φ)) (finiteRhs (fun i ↦ (boxBounds a b l u i : K)))
  rw [finite_rows_iff, hm]
  simp only [boundedActivities, Set.mem_ofPred_eq, fromRows_mulVec, neg_mulVec, one_mulVec,
    Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, boxBounds, Pi.neg_apply, Int.cast_neg,
    neg_le_neg_iff, intVec]
  tauto

private theorem box_matrix_tu {A : Mat ℤ m n} (hA : TotallyUnimodular A) :
    TotallyUnimodular (finiteRows (boxMatrix A)) := by
  let s : Fin m ⊕ Fin m → ℤˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hsign := tu_signs (hA.submatrix (Sum.elim id id) id) s (fun _ ↦ 1)
  have hdup : TotallyUnimodular (A.fromRows (-A)) := by
    have he : A.fromRows (-A) = (fun i j ↦ (s i : ℤ) * (A.submatrix (Sum.elim id id) id) i j * ((1 : ℤˣ) : ℤ)) := by
      ext (i | i) j <;> simp [s]
    rw [he]
    exact hsign
  apply Matrix.IsTotallyUnimodular.submatrix
  apply hdup.fromRows_unitlike
  rintro _ (i | i)
  · refine ⟨i, 1, ?_⟩
    ext j
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  · refine ⟨i, -1, ?_⟩
    ext j
    by_cases h : i = j <;> simp [Matrix.one_apply, Pi.single_apply, h, eq_comm]

theorem box_vertices {A : Mat ℤ m n} (hA : TotallyUnimodular A)
    (a b : Vec ℤ m) (l u : Vec ℤ n) :
    (boundedActivities (K := K) A a b l u).extremePoints K ⊆ Set.range (intVec K) := by
  rw [box_as_feasible]
  exact integral_vertices (box_matrix_tu hA) _

private theorem box_hull (A : Mat ℤ m n) (a b : Vec ℤ m) (l u : Vec ℤ n) :
    let P := boundedActivities (K := K) A a b l u
    P = convexHull K (P.extremePoints K) := by
  dsimp only
  have hbound : ∃ M : K, ∀ x ∈ boundedActivities (K := K) A a b l u, ∀ j, |x j| ≤ M := by
    let f (j : Fin n) : K := |(l j : K)| + |(u j : K)|
    refine ⟨∑ j, f j, fun x hx j ↦ ?_⟩
    apply le_trans _ (Finset.single_le_sum (f := f) (fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j))
    have hl := hx.1 j
    have hu := hx.2.1 j
    change (l j : K) ≤ x j at hl
    change x j ≤ (u j : K) at hu
    dsimp [f]
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (l j : K), le_abs_self (u j : K), abs_nonneg (l j : K), abs_nonneg (u j : K)]
  rw [box_as_feasible] at hbound ⊢
  exact (bounded_hull _ _ hbound).2

private theorem exists_integer_in_box {A : Mat ℤ m n}
    (hv : ∀ (a b : Vec ℤ m) (l u : Vec ℤ n),
      (boundedActivities (K := K) A a b l u).extremePoints K ⊆ Set.range (intVec K))
    {a b : Vec ℤ m} {l u : Vec ℤ n} (hne : (boundedActivities (K := K) A a b l u).Nonempty) :
    ∃ z : Vec ℤ n, intVec K z ∈ boundedActivities (K := K) A a b l u := by
  let Q := boundedActivities (K := K) A a b l u
  have he : Q = convexHull K (Q.extremePoints K) := box_hull ..
  have hne' : Q.Nonempty := hne
  obtain ⟨x, hx⟩ : (Q.extremePoints K).Nonempty := convexHull_nonempty_iff.mp (he ▸ hne')
  obtain ⟨z, rfl⟩ := hv _ _ _ _ hx
  exact ⟨z, hx.1⟩

private theorem round_all [FloorRing K] {A : Mat ℤ m n}
    (hv : ∀ (a b : Vec ℤ m) (l u : Vec ℤ n),
      (boundedActivities (K := K) A a b l u).extremePoints K ⊆ Set.range (intVec K))
    (x : Vec K n) :
    ∃ z : Vec ℤ n, (∀ j, ⌊x j⌋ ≤ z j ∧ z j ≤ ⌈x j⌉) ∧
      ∀ i, ⌊(A.map (Int.castRingHom K) *ᵥ x) i⌋ ≤ (A *ᵥ z) i ∧
        (A *ᵥ z) i ≤ ⌈(A.map (Int.castRingHom K) *ᵥ x) i⌉ := by
  let y := A.map (Int.castRingHom K) *ᵥ x
  obtain ⟨z, hz⟩ := exists_integer_in_box hv (a := fun i ↦ ⌊y i⌋) (b := fun i ↦ ⌈y i⌉)
    (l := fun j ↦ ⌊x j⌋) (u := fun j ↦ ⌈x j⌉)
    ⟨x, fun j ↦ Int.floor_le _, fun j ↦ Int.le_ceil _, fun i ↦ Int.floor_le _, fun i ↦ Int.le_ceil _⟩
  refine ⟨z, fun j ↦ ⟨Int.cast_le.mp (hz.1 j), Int.cast_le.mp (hz.2.1 j)⟩, fun i ↦ ?_⟩
  have he := (Int.castRingHom K).map_mulVec A z i
  exact ⟨Int.cast_le.mp (le_trans (hz.2.2.1 i) he.symm.le),
    Int.cast_le.mp (le_trans he.le (hz.2.2.2 i))⟩

end Integrality

private theorem balanced_of_tu {m n : ℕ} {A : Mat ℤ m n} (hA : TotallyUnimodular A) :
    BalancedColumnSums A := by
  classical
  intro s
  let x (j : Fin n) : ℚ := if j ∈ s then 1/2 else 0
  obtain ⟨z, hz, hAz⟩ := round_all (box_vertices hA) x
  have hs (j) : if j ∈ s then (z j = 0 ∨ z j = 1) else z j = 0 := by
    have h := hz j
    by_cases hj : j ∈ s <;> norm_num [x, hj] at h ⊢ <;> omega
  let p := s.filter (fun j ↦ z j = 1)
  have hp : p ⊆ s := Finset.filter_subset ..
  refine ⟨p, hp, fun i ↦ ?_⟩
  have hzj (j) : z j = if j ∈ p then 1 else 0 := by
    have h := hs j
    by_cases hj : j ∈ s <;> simp [p, hj] at h ⊢
    rcases h with h | h <;> simp [h]
    exact h
  have hi : (A *ᵥ z) i = ∑ j ∈ p, A i j := by simp [Matrix.mulVec, dotProduct, hzj, mul_ite]
  let y := ((∑ j ∈ s, A i j : ℤ) : ℚ) / 2
  have hy : (A.map (Int.castRingHom ℚ) *ᵥ x) i = y := by
    simp [y, Matrix.mulVec, dotProduct, x, mul_ite, div_eq_mul_inv, Finset.sum_mul]
  have hb := hAz i
  rw [hy, hi] at hb
  have hl := Int.lt_floor_add_one y
  have hu := Int.ceil_lt_add_one y
  have hl' : (⌊y⌋ : ℚ) ≤ ((∑ j ∈ p, A i j : ℤ) : ℚ) := by exact_mod_cast hb.1
  have hu' : ((∑ j ∈ p, A i j : ℤ) : ℚ) ≤ (⌈y⌉ : ℚ) := by exact_mod_cast hb.2
  have hsum := Finset.sum_sdiff hp (f := A i)
  dsimp [y] at *
  have hlo : (-2 : ℤ) < 2 * (∑ j ∈ p, A i j) - ∑ j ∈ s, A i j := by
    exact_mod_cast (show (-2 : ℚ) < 2 * ((∑ j ∈ p, A i j : ℤ) : ℚ) - ((∑ j ∈ s, A i j : ℤ) : ℚ) by linarith)
  have hup : 2 * (∑ j ∈ p, A i j) - (∑ j ∈ s, A i j) < 2 := by
    exact_mod_cast (show 2 * ((∑ j ∈ p, A i j : ℤ) : ℚ) - ((∑ j ∈ s, A i j : ℤ) : ℚ) < 2 by linarith)
  unfold Ternary
  omega

private theorem balanced_signs {m n k : ℕ} {A : Mat ℤ m n} (hA : BalancedColumnSums A)
    (g : Fin k → Fin n) (hg : Function.Injective g) (S : Finset (Fin k)) :
    ∃ w : Vec ℤ k, (∀ j, if j ∈ S then (w j = 1 ∨ w j = -1) else w j = 0) ∧
      ∀ i, Ternary ((A.submatrix id g *ᵥ w) i) := by
  classical
  let s := S.image g
  obtain ⟨p, hp, h⟩ := hA s
  let w j : ℤ := if g j ∈ p then 1 else if g j ∈ s \ p then -1 else 0
  refine ⟨w, ?_, fun i ↦ ?_⟩
  · intro j
    by_cases hj : j ∈ S
    · have hmem : g j ∈ s := Finset.mem_image_of_mem _ hj
      by_cases h' : g j ∈ p <;> simp [w, hj, hmem, h']
    · have hmem : g j ∉ s := by simpa [s, hg.eq_iff] using hj
      have h' : g j ∉ p := fun h' ↦ hmem (hp h')
      simp [w, hj, hmem, h']
  let f (j : Fin n) : ℤ := if j ∈ p then A i j else if j ∈ s \ p then -A i j else 0
  have he : (A.submatrix id g *ᵥ w) i = ∑ j ∈ S, f (g j) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ S)]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [f, w, mul_ite]
    · intro j _ hj
      have hmem : g j ∉ s := by simpa [s, hg.eq_iff] using hj
      have h' : g j ∉ p := fun h' ↦ hmem (hp h')
      simp [w, h', hmem]
  have hf : ∑ j ∈ s, f j = (∑ j ∈ p, A i j) - ∑ j ∈ s \ p, A i j := by
    have hpoint (j) : f j = (if j ∈ p then A i j else 0) -
        (if j ∈ s \ p then A i j else 0) := by
      by_cases h' : j ∈ p <;> simp [f, h'] <;> split_ifs <;> simp
    simp only [hpoint, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hp,
      Finset.inter_eq_right.mpr (Finset.sdiff_subset (s := s) (t := p))]
  rw [he, ← Finset.sum_image hg.injOn, ← show s = S.image g from rfl, hf]
  exact h i

private theorem ternary_iff_abs (a : ℤ) : Ternary a ↔ |a| ≤ 1 := by
  rw [abs_le, Ternary]
  omega

private theorem tu_of_balanced {m n : ℕ} {A : Mat ℤ m n} (hA : BalancedColumnSums A) :
    TotallyUnimodular A := by
  intro k
  induction k with
  | zero => intro r g _ _; exact ⟨1, by simp⟩
  | succ k ih =>
    intro r g hr hg
    let M := A.submatrix r g
    change M.det ∈ _
    rw [sign_iff_abs_le]
    by_cases hd : M.det = 0
    · simp [hd]
    let c := M.adjugate.col 0
    have hc (j) : Ternary (c j) := by
      change Ternary (M.adjugate j 0)
      rw [ternary_iff_abs, adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow]
      simp only [abs_neg, abs_one, one_pow, one_mul]
      exact (sign_iff_abs_le _).mp (ih (r ∘ (0 : Fin (k+1)).succAbove) (g ∘ j.succAbove)
        (hr.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective))
    have hMc : M *ᵥ c = Pi.single 0 M.det := by
      ext i
      change (M *ᵥ M.adjugate.col 0) i = _
      rw [← col_mul_eq_mulVec_col, mul_adjugate]
      change M.det * (1 : Mat ℤ (k+1) (k+1)) i 0 = _
      simp [Matrix.one_apply, Pi.single_apply, mul_ite]
    have hne : c ≠ 0 := by
      intro h
      have hz := congrFun hMc (0 : Fin (k+1))
      simp [h] at hz
      exact hd hz.symm
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := Function.ne_iff.mp hne
    let S := Finset.univ.filter (fun j ↦ c j ≠ 0)
    obtain ⟨w, hw, hMw⟩ := balanced_signs hA g hg S
    have hsign (a) : if c a ≠ 0 then (w a = 1 ∨ w a = -1) else w a = 0 := by
      simpa [S] using hw a
    have hpar (a) : ∃ q : ℤ, w a = c a + 2*q := by
      have h := hsign a
      have ht := hc a
      unfold Ternary at ht
      split at h <;> exact ⟨(w a - c a)/2, by omega⟩
    choose q hq using hpar
    have he : w = c + (2 : ℤ) • q := funext hq
    let t := (M *ᵥ w) 0
    have hMw' (i) : Ternary ((M *ᵥ w) i) := hMw (r i)
    have htw : M *ᵥ w = Pi.single 0 t := by
      ext i
      by_cases hi : i = 0
      · subst i; simp [t]
      · have h := hMw' i
        have hz : (M *ᵥ w) i = 2 * (M *ᵥ q) i := by
          rw [he, mulVec_add, mulVec_smul, hMc]
          simp [hi]
        rw [Pi.single_eq_of_ne hi]
        unfold Ternary at h
        omega
    have had := congrFun (congrArg (fun v ↦ M.adjugate *ᵥ v) htw) j
    change (M.adjugate *ᵥ M *ᵥ w) j = (M.adjugate *ᵥ Pi.single 0 t) j at had
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_single] at had
    change M.det * w j = c j * t at had
    have h := hsign j
    rw [if_pos hj] at h
    have hcj := hc j
    have ht := hMw' 0
    change Ternary t at ht
    rcases h with h | h <;> rcases hcj with h' | h' | h' <;> rcases ht with h'' | h'' | h'' <;>
      simp [h, h', h''] at had <;> rw [abs_le] <;> omega

theorem ghouilaHouri : GhouilaHouri := by
  intro m n A
  have h (B : Mat ℤ m n) : TotallyUnimodular B ↔ BalancedColumnSums B := ⟨balanced_of_tu, tu_of_balanced⟩
  exact ⟨h A, (transpose_isTotallyUnimodular_iff A).symm.trans ⟨balanced_of_tu, tu_of_balanced⟩⟩

section Signing

variable {m n : ℕ}

private def columnGraph (A : Mat ℤ (m+1) n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ i : Fin m, A i.succ x ≠ 0 ∧ A i.succ y ≠ 0
  symm := ⟨fun x y ⟨h, i, hx, hy⟩ ↦ ⟨h.symm, i, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem abs_entry (A : Mat ℤ m n) (hA : TotallyUnimodular A)
    (i j) (h : A i j ≠ 0) : |A i j| = 1 := by
  have ht := (sign_iff_abs_le _).mp (hA.apply i j)
  have hp := abs_pos.mpr h
  omega

private theorem signs_on_columns {k : ℕ} (A : Mat ℤ m n) (hA : TotallyUnimodular A)
    (f : Fin k → Fin n) (hf : Function.Injective f) :
    ∃ w : Vec ℤ k, (∀ j, |w j| = 1) ∧ ∀ i, Ternary ((A.submatrix id f *ᵥ w) i) := by
  obtain ⟨w, hw, ha⟩ := balanced_signs (balanced_of_tu hA) f hf Finset.univ
  refine ⟨w, fun j ↦ ?_, ha⟩
  have h := hw j
  simp only [Finset.mem_univ, if_true] at h
  rcases h with h | h <;> simp [h]

private theorem cancel_pair {k : ℕ} {A : Mat ℤ m n} (hA : TotallyUnimodular A)
    {f : Fin k → Fin n} {w : Vec ℤ k} (hw : ∀ j, |w j| = 1)
    (ha : ∀ i, Ternary ((A.submatrix id f *ᵥ w) i)) (i : Fin m) (a b : Fin k)
    (hab : a ≠ b) (hx : A i (f a) ≠ 0) (hy : A i (f b) ≠ 0)
    (hz : ∀ j, j ≠ a → j ≠ b → A i (f j) = 0) :
    A i (f a) * w a = -(A i (f b) * w b) := by
  let g (j : Fin k) := A i (f j) * w j
  have hs : (∑ j, g j) = g a + g b := by
    rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset _))]
    · simp [hab]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [g, hz j hj.1 hj.2]
  have ht := ha i
  change Ternary (∑ j, g j) at ht
  rw [hs, ternary_iff_abs, abs_le] at ht
  have h₁ : |g a| = 1 := by dsimp [g]; rw [abs_mul, abs_entry _ hA _ _ hx, hw, one_mul]
  have h₂ : |g b| = 1 := by dsimp [g]; rw [abs_mul, abs_entry _ hA _ _ hy, hw, one_mul]
  change g a = -g b
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at h₁ h₂
  omega

private theorem square_of_abs_one {a : ℤ} (ha : |a| = 1) : a * a = 1 := by
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at ha
  rcases ha with rfl | rfl <;> decide

private theorem path_sign_ratio {A B : Mat ℤ (m+1) n}
    (hA : TotallyUnimodular A) (hB : TotallyUnimodular B)
    (hpat : ∀ i j, A i j = 0 ↔ B i j = 0) (hold : ∀ i : Fin m, ∀ j, A i.succ j = B i.succ j)
    (x y : Fin n) (hr : (columnGraph A).Reachable x y)
    (hx : A 0 x ≠ 0) (hy : A 0 y ≠ 0) :
    A 0 x * B 0 x = A 0 y * B 0 y := by
  classical
  by_cases he : x = y
  · simp [he]
  let G := columnGraph A
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  let f (j : Fin (p.length+1)) := p.getVert j.val
  have hd (j) : G.dist x (f j) = j.val := by
    have h := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take j.val)
    rw [p.take_length] at h
    exact h.symm.trans (Nat.min_eq_left (by omega))
  have hf : Function.Injective f := fun i j h ↦ Fin.ext ((hd i).symm.trans ((congrArg (G.dist x) h).trans (hd j)))
  have hfirst : f 0 = x := p.getVert_zero
  have hlast : f (Fin.last p.length) = y := p.getVert_length
  by_cases hinter : ∃ j, 0 < j.val ∧ j.val < p.length ∧ A 0 (f j) ≠ 0
  · obtain ⟨j, hj, hj', hmem⟩ := hinter
    have h₁ : G.dist x (f j) < G.dist x y := by rw [hd]; exact hj'.trans_eq hp
    have h₂ : G.dist (f j) y < G.dist x y := by
      have h := SimpleGraph.dist_le (p.drop j.val)
      rw [p.drop_length] at h
      change (columnGraph A).dist (p.getVert j.val) y < (columnGraph A).dist x y
      omega
    exact (path_sign_ratio hA hB hpat hold x (f j) (p.take j.val).reachable hx hmem).trans
      (path_sign_ratio hA hB hpat hold (f j) y (p.drop j.val).reachable hmem hy)
  · obtain ⟨u, hu, hAu⟩ := signs_on_columns A hA f hf
    obtain ⟨v, hv, hBv⟩ := signs_on_columns B hB f hf
    have hstep (j : Fin p.length) : u j.castSucc * v j.castSucc = u j.succ * v j.succ := by
      obtain ⟨_, i, hi, hi'⟩ := p.adj_getVert_succ j.isLt
      change A i.succ (f j.castSucc) ≠ 0 at hi
      change A i.succ (f j.succ) ≠ 0 at hi'
      have hz (a) (h₁ : a ≠ j.castSucc) (h₂ : a ≠ j.succ) : A i.succ (f a) = 0 := by
        by_contra hne
        have hleft : G.Adj (f j.castSucc) (f a) := ⟨fun h ↦ h₁ (hf h.symm), i, hi, hne⟩
        have hright : G.Adj (f j.succ) (f a) := ⟨fun h ↦ h₂ (hf h.symm), i, hi', hne⟩
        have hl := hleft.diff_dist_adj (u := x)
        have hr' := hright.diff_dist_adj (u := x)
        simp only [hd, Fin.val_castSucc, Fin.val_succ] at hl hr'
        have h₁' : a.val ≠ j.val := fun h ↦ h₁ (Fin.ext h)
        have h₂' : a.val ≠ j.val + 1 := fun h ↦ h₂ (Fin.ext h)
        omega
      have hne : j.castSucc ≠ j.succ := by intro h; have := congrArg Fin.val h; simp at this
      have ha := cancel_pair hA hu hAu i.succ _ _ hne hi hi' hz
      have hb := cancel_pair hB hv hBv i.succ _ _ hne ((hpat ..).not.mp hi) ((hpat ..).not.mp hi')
        (fun a h₁ h₂ ↦ (hpat ..).mp (hz a h₁ h₂))
      simp only [← hold] at hb
      have hs := congrArg₂ (· * ·) ha hb
      calc
        _ = (A i.succ (f j.castSucc) * A i.succ (f j.castSucc)) * (u j.castSucc * v j.castSucc) := by
          rw [square_of_abs_one (abs_entry _ hA _ _ hi), one_mul]
        _ = (A i.succ (f j.succ) * A i.succ (f j.succ)) * (u j.succ * v j.succ) := by
          linear_combination hs
        _ = _ := by rw [square_of_abs_one (abs_entry _ hA _ _ hi'), one_mul]
    have hconst (j : Fin (p.length+1)) : u 0 * v 0 = u j * v j := by
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih => exact ih.trans (hstep i)
    let a : Fin (p.length+1) := 0
    let b := Fin.last p.length
    have hab : a ≠ b := fun h ↦ he (hfirst.symm.trans ((congrArg f h).trans hlast))
    have hxa : A 0 (f a) ≠ 0 := hfirst ▸ hx
    have hyb : A 0 (f b) ≠ 0 := hlast ▸ hy
    have hz (j) (h₁ : j ≠ a) (h₂ : j ≠ b) : A 0 (f j) = 0 := by
      by_contra h
      exact hinter ⟨j, Fin.pos_iff_ne_zero.mpr h₁, lt_of_le_of_ne (by omega) (fun he ↦ h₂ (Fin.ext he)), h⟩
    have ha := cancel_pair hA hu hAu 0 a b hab hxa hyb hz
    have hb := cancel_pair hB hv hBv 0 a b hab ((hpat ..).not.mp hxa) ((hpat ..).not.mp hyb)
      (fun j h₁ h₂ ↦ (hpat ..).mp (hz j h₁ h₂))
    have hs := congrArg₂ (· * ·) ha hb
    have hfactors : (A 0 (f a) * B 0 (f a)) * (u a * v a) = (A 0 (f b) * B 0 (f b)) * (u b * v b) := by
      linear_combination hs
    rw [show u a * v a = u b * v b from hconst b] at hfactors
    have hne : u b * v b ≠ 0 := mul_ne_zero (abs_pos.mp (by rw [hu]; decide)) (abs_pos.mp (by rw [hv]; decide))
    simpa only [show f a = x from hfirst, show f b = y from hlast] using mul_right_cancel₀ hne hfactors
termination_by (columnGraph A).dist x y

/-- Once the lower rows match, one column flip per connected component suffices. -/
private theorem extend_signing {A B : Mat ℤ (m+1) n}
    (hA : TotallyUnimodular A) (hB : TotallyUnimodular B)
    (hpat : ∀ i j, A i j = 0 ↔ B i j = 0) (hold : ∀ i : Fin m, ∀ j, A i.succ j = B i.succ j) :
    ∃ (s : Fin (m+1) → ℤˣ) (t : Fin n → ℤˣ), ∀ i j, B i j = (s i : ℤ) * A i j * (t j : ℤ) := by
  classical
  let G := columnGraph A
  let negComp j := ∃ k, G.Reachable j k ∧ A 0 k * B 0 k = -1
  let t (j) : ℤˣ := if negComp j then -1 else 1
  have hcomp {j k} (hr : G.Reachable j k) : t j = t k := by
    have heq : negComp j ↔ negComp k :=
      ⟨fun ⟨a, h, e⟩ ↦ ⟨a, hr.symm.trans h, e⟩, fun ⟨a, h, e⟩ ↦ ⟨a, hr.trans h, e⟩⟩
    simp only [t, heq]
  have htop (j) : B 0 j = A 0 j * (t j : ℤ) := by
    by_cases hj : A 0 j = 0
    · simp [hj, (hpat ..).mp hj]
    have h₁ := abs_entry _ hA _ _ hj
    have h₂ := abs_entry _ hB _ _ ((hpat ..).not.mp hj)
    have hneg : negComp j ↔ A 0 j * B 0 j = -1 := by
      constructor
      · rintro ⟨k, hr, h⟩
        have hk : A 0 k ≠ 0 := by intro hk; simp [hk] at h
        exact (path_sign_ratio hA hB hpat hold _ _ hr hj hk).trans h
      · exact fun h ↦ ⟨j, SimpleGraph.Reachable.refl _, h⟩
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at h₁ h₂
    rcases h₁ with h | h <;> rcases h₂ with h' | h' <;> simp [t, hneg, h, h']
  have hrow (i : Fin m) : ∃ s : ℤˣ, ∀ j, B i.succ j = (s : ℤ) * A i.succ j * (t j : ℤ) := by
    by_cases hne : ∃ k, A i.succ k ≠ 0
    · obtain ⟨k, hk⟩ := hne
      refine ⟨t k, fun j ↦ ?_⟩
      rw [← hold]
      by_cases hj : A i.succ j = 0
      · simp [hj]
      have hr : G.Reachable j k := by
        by_cases he : j = k
        · exact he ▸ SimpleGraph.Reachable.refl _
        · exact (show G.Adj j k from ⟨he, i, hj, hk⟩).reachable
      rw [hcomp hr]
      rcases Int.isUnit_iff.mp (t k).isUnit with h | h <;> simp [h]
    · exact ⟨1, fun j ↦ by rw [← hold, not_not.mp (fun h ↦ hne ⟨j, h⟩)]; simp⟩
  choose s hs using hrow
  refine ⟨Fin.cases 1 s, t, ?_⟩
  intro i
  refine Fin.cases (fun j ↦ ?_) (fun i j ↦ ?_) i
  · simpa using htop j
  · simpa using hs i j

theorem uniqueSigning : UniqueSigning := by
  intro m
  induction m with
  | zero =>
    intro n A B _ _ _
    exact ⟨fun _ ↦ 1, fun _ ↦ 1, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro n A B hA hB hpat
    obtain ⟨s, t, he⟩ := ih n (A.submatrix Fin.succ id) (B.submatrix Fin.succ id)
      (hA.submatrix _ _) (hB.submatrix _ _) (fun i j ↦ hpat i.succ j)
    let r : Fin (m+1) → ℤˣ := Fin.cases 1 s
    let C : Mat ℤ (m+1) n := fun i j ↦ (r i : ℤ) * A i j * (t j : ℤ)
    have hC := tu_signs hA r t
    have hpat' (i j) : C i j = 0 ↔ B i j = 0 := by
      simpa [C, Units.ne_zero] using hpat i j
    have he' (i : Fin m) (j) : C i.succ j = B i.succ j := (he i j).symm
    obtain ⟨s', t', h'⟩ := extend_signing (A := C) hC hB hpat' he'
    refine ⟨fun i ↦ s' i * r i, fun j ↦ t j * t' j, fun i j ↦ ?_⟩
    rw [h']
    simp only [C, Units.val_mul]
    ring

end Signing

end GroupOptimization.Polyhedra
