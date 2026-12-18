import GroupOptimization.Statements.SignedSums
import GroupOptimization.Matroid.Sums
import GroupOptimization.Computation.IntArithProgram
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.DeriveFintype

/-! Signed block factors for a supplied separation. -/

namespace GroupOptimization.SignedSums

open Matrix
open scoped BigOperators

variable {m r p q h s : ℕ}

/-- In the upper coordinates of the common plane, the ordered interface
columns are the first two units and the negative of their sum. -/
def triangleMatrix : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, -1; 0, 1, -1]

theorem triangle_action (t : Fin 3 → ℤ) :
    triangleMatrix *ᵥ t = ![t 0 - t 2, t 1 - t 2] := by
  ext i
  fin_cases i <;> simp [triangleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

theorem triangle_surjective : Function.Surjective triangleMatrix.mulVec := by
  intro u
  refine ⟨![u 0, u 1, 0], ?_⟩
  rw [triangle_action]
  ext i
  fin_cases i <;> simp

theorem triangle_compatible (a b : Fin 3 → ℤ) :
    tracePartial a + tracePartial b = 0 ↔ triangleMatrix *ᵥ a + triangleMatrix *ᵥ b = 0 := by
  rw [triangle_action, triangle_action]
  constructor
  · intro he
    have h₀ := congrFun he 0
    have h₂ := congrFun he 2
    ext i
    fin_cases i <;> simp_all [tracePartial] <;> omega
  · intro he
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    ext i
    fin_cases i <;> simp_all [tracePartial] <;> omega

/-- The old labels retain their order and both factors use the same interface matrix. -/
def leftBlock {X : Finset (Fin m)} (D : Matrix (Fin p) ↥X ℤ)
    (U : Matrix (Fin p) (Fin h) ℤ) (F : Matrix (Fin h) (Fin s) ℤ) : Factor X s :=
  ⟨p, D.fromCols (U * F)⟩

def rightBlock {Y : Finset (Fin m)} (V : Matrix (Fin h) ↥Y ℤ)
    (E : Matrix (Fin q) ↥Y ℤ) (F : Matrix (Fin h) (Fin s) ℤ) : Factor Y s :=
  ⟨h + q, (fromBlocks V F E 0).submatrix finSumFinEquiv.symm id⟩

private theorem rightBlock_eq_zero {Y : Finset (Fin m)} (V : Matrix (Fin h) ↥Y ℤ)
    (E : Matrix (Fin q) ↥Y ℤ) (F : Matrix (Fin h) (Fin s) ℤ) (y : ↥Y → ℤ) (b : Fin s → ℤ) :
    (rightBlock V E F).matrix *ᵥ Sum.elim y b = 0 ↔ V *ᵥ y + F *ᵥ b = 0 ∧ E *ᵥ y = 0 := by
  have hh (i : Fin h ⊕ Fin q) :
      ((rightBlock V E F).matrix *ᵥ Sum.elim y b) (finSumFinEquiv i) =
        Sum.elim (V *ᵥ y + F *ᵥ b) (E *ᵥ y) i := by
    change (fun j ↦ fromBlocks V F E 0 (finSumFinEquiv.symm (finSumFinEquiv i)) j) ⬝ᵥ
      Sum.elim y b = _
    rw [Equiv.symm_apply_apply]
    change (fromBlocks V F E 0 *ᵥ Sum.elim y b) i = _
    simp [fromBlocks_mulVec, Function.comp_def]
  constructor
  · intro he
    exact ⟨funext fun i ↦ (hh (.inl i)).symm.trans (congrFun he _),
      funext fun i ↦ (hh (.inr i)).symm.trans (congrFun he _)⟩
  · rintro ⟨ht, hb⟩
    ext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> rw [hh, ht, hb] <;> rfl

/-- A surjective integral interface gives an integral lift. The upper parent equation
substitutes the entire transmitted vector, so the number of interface labels may
exceed the dimension of their span. -/
theorem kernelGluing_blocks {X : Finset (Fin m)} (A : Matrix (Fin r) (Fin m) ℤ)
    (D : Matrix (Fin p) ↥X ℤ) (U : Matrix (Fin p) (Fin h) ℤ)
    (V : Matrix (Fin h) ↥(Xᶜ) ℤ) (E : Matrix (Fin q) ↥(Xᶜ) ℤ)
    (F : Matrix (Fin h) (Fin s) ℤ) (hsurj : Function.Surjective F.mulVec)
    (compatible : (Fin s → ℤ) → (Fin s → ℤ) → Prop)
    (hcompat : ∀ a b, compatible a b ↔ F *ᵥ a + F *ᵥ b = 0)
    (hA : ∀ z, A *ᵥ z = 0 ↔
      D *ᵥ (fun j ↦ z j.val) + U *ᵥ (V *ᵥ (fun j ↦ z j.val)) = 0 ∧
      E *ᵥ (fun j ↦ z j.val) = 0) :
    KernelGluing A (leftBlock D U F) (rightBlock V E F) compatible := by
  intro z
  rw [hA]
  let y := V *ᵥ (fun j ↦ z j.val)
  have leftEq (a : Fin s → ℤ) :
      (leftBlock D U F).matrix *ᵥ Sum.elim (fun j ↦ z j.val) a =
        D *ᵥ (fun j ↦ z j.val) + U *ᵥ (F *ᵥ a) := by
    simp [leftBlock, Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨hu, hb⟩
    obtain ⟨a, ha⟩ := hsurj y
    refine ⟨a, -a, ?_, ?_, (hcompat a (-a)).mpr (by rw [mulVec_neg, add_neg_cancel])⟩
    · rw [leftEq, ha]
      exact hu
    · apply (rightBlock_eq_zero ..).mpr
      exact ⟨by rw [mulVec_neg, ha]; exact add_neg_cancel y, hb⟩
  · rintro ⟨a, b, hl, hr, hc⟩
    obtain ⟨hv, hb⟩ := (rightBlock_eq_zero ..).mp hr
    have hfa := eq_neg_of_add_eq_zero_left ((hcompat a b).mp hc)
    have hv' := eq_neg_of_add_eq_zero_left hv
    rw [leftEq, hfa, ← hv'] at hl
    exact ⟨hl, hb⟩

/-- A triple yields the positive elementary circuit precisely when its only dependencies
are the multiples of the all-ones triple. Other columns can be arbitrary. -/
theorem positiveTriangle_of_fresh_kernel {X : Finset (Fin m)} (L : Factor X 3)
    (hk : ∀ t : Fin 3 → ℤ, L.matrix *ᵥ Sum.elim (fun _ ↦ 0) t = 0 ↔
      ∀ j, t j = t 0) : PositiveTriangle L := by
  let c : ↥X ⊕ Fin 3 → ℤ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  change Polyhedra.ElementaryCircuit L.matrix c
  refine ⟨?_, (hk _).mpr (fun _ ↦ rfl), ?_, ?_⟩
  · intro h
    have hc := congrFun h (Sum.inr 0)
    exact one_ne_zero (α := ℤ) hc
  · apply Nat.dvd_one.mp
    exact Finset.gcd_dvd (f := fun j ↦ (c j).natAbs) (Finset.mem_univ (Sum.inr 0))
  · intro w hn hw hs
    have old (i : ↥X) : w (.inl i) = 0 := by
      by_contra hi
      exact (hs (show Sum.inl i ∈ Function.support w from hi)) rfl
    let t (j : Fin 3) := w (.inr j)
    have he : w = Sum.elim (fun _ ↦ 0) t := by
      funext i
      cases i with
      | inl i => exact old i
      | inr j => rfl
    have ht := (hk t).mp (he ▸ hw)
    have h₀ : t 0 ≠ 0 := by
      intro h
      apply hn
      ext (i | j)
      · exact old i
      · exact (ht j).trans h
    apply Set.Subset.antisymm hs
    rintro (i | j) hi
    · exact (hi rfl).elim
    · change t j ≠ 0
      rwa [ht j]

theorem triangle_kernel (t : Fin 3 → ℤ) :
    triangleMatrix *ᵥ t = 0 ↔ ∀ j, t j = t 0 := by
  rw [triangle_action]
  constructor
  · intro ht j
    have h₀ := congrFun ht 0
    have h₁ := congrFun ht 1
    fin_cases j <;> simp_all <;> omega
  · intro h
    ext i
    fin_cases i <;> simp [h 1, h 2]

theorem positiveTriangle_leftBlock {X : Finset (Fin m)} (D : Matrix (Fin p) ↥X ℤ)
    (U : Matrix (Fin p) (Fin 2) ℤ) (hu : Function.Injective U.mulVec) :
    PositiveTriangle (leftBlock D U triangleMatrix) := by
  apply positiveTriangle_of_fresh_kernel
  intro t
  rw [← triangle_kernel]
  change (D.fromCols (U * triangleMatrix)) *ᵥ Sum.elim 0 t = 0 ↔ _
  rw [fromCols_mulVec_sumElim, mulVec_zero, zero_add, ← mulVec_mulVec]
  simpa only [mulVec_zero] using (hu.eq_iff (a := triangleMatrix *ᵥ t) (b := 0))

theorem positiveTriangle_rightBlock {Y : Finset (Fin m)} (V : Matrix (Fin 2) ↥Y ℤ)
    (E : Matrix (Fin q) ↥Y ℤ) : PositiveTriangle (rightBlock V E triangleMatrix) := by
  apply positiveTriangle_of_fresh_kernel
  intro t
  change (rightBlock V E triangleMatrix).matrix *ᵥ Sum.elim 0 t = 0 ↔ _
  rw [rightBlock_eq_zero, ← triangle_kernel]
  simp

theorem kernelGluing_singleton {X : Finset (Fin m)} (A : Matrix (Fin r) (Fin m) ℤ)
    (D : Matrix (Fin p) ↥X ℤ) (U : Matrix (Fin p) (Fin 1) ℤ)
    (V : Matrix (Fin 1) ↥(Xᶜ) ℤ) (E : Matrix (Fin q) ↥(Xᶜ) ℤ)
    (hA : ∀ z, A *ᵥ z = 0 ↔
      D *ᵥ (fun j ↦ z j.val) + U *ᵥ (V *ᵥ (fun j ↦ z j.val)) = 0 ∧
      E *ᵥ (fun j ↦ z j.val) = 0) :
    KernelGluing A (leftBlock D U (1 : Matrix (Fin 1) (Fin 1) ℤ)) (rightBlock V E 1)
      (fun a b ↦ a 0 + b 0 = 0) := by
  refine kernelGluing_blocks _ _ _ _ _ _ (fun u ↦ ⟨u, one_mulVec u⟩) _ ?_ hA
  intro a b
  rw [one_mulVec, one_mulVec]
  exact ⟨fun h ↦ funext fun i ↦ (Subsingleton.elim i 0) ▸ h, fun h ↦ congrFun h 0⟩

theorem kernelGluing_triangle {X : Finset (Fin m)} (A : Matrix (Fin r) (Fin m) ℤ)
    (D : Matrix (Fin p) ↥X ℤ) (U : Matrix (Fin p) (Fin 2) ℤ)
    (V : Matrix (Fin 2) ↥(Xᶜ) ℤ) (E : Matrix (Fin q) ↥(Xᶜ) ℤ)
    (hA : ∀ z, A *ᵥ z = 0 ↔
      D *ᵥ (fun j ↦ z j.val) + U *ᵥ (V *ᵥ (fun j ↦ z j.val)) = 0 ∧
      E *ᵥ (fun j ↦ z j.val) = 0) :
    KernelGluing A (leftBlock D U triangleMatrix) (rightBlock V E triangleMatrix)
      (fun a b ↦ tracePartial a + tracePartial b = 0) :=
  kernelGluing_blocks _ _ _ _ _ _ triangle_surjective _ triangle_compatible hA

section Coordinates

open Set Submodule

/-- Cut connectivity is the dimension of the common column space. -/
theorem finrank_intersection {K : Type} [Field K] {M : Matroid (Fin m)}
    {A : Matrix (Fin r) (Fin m) K} (hrep : BinaryMatroids.Represents A M)
    {X : Set (Fin m)} (hX : X ⊆ M.E) :
    Module.finrank K (span K (A.col '' X) ⊓ span K (A.col '' (M.E \ X)) :
      Submodule K (Fin r → K)) = BinaryMatroids.connectivity M X := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (span K (A.col '' X))
    (span K (A.col '' (M.E \ X)))
  rw [← span_union, ← image_union, union_sdiff_cancel hX] at hs
  unfold BinaryMatroids.connectivity
  rw [BinaryMatroids.rank_columns hrep hX, BinaryMatroids.rank_columns hrep sdiff_subset,
    BinaryMatroids.rank_columns hrep Subset.rfl]
  omega

private theorem represents_mul {J : Type} {M : Matroid J} {A : Matrix (Fin r) J ℤ}
    (P : Matrix (Fin r) (Fin r) ℤ) (hP : IsUnit P)
    (hrep : BinaryMatroids.Represents (A.map (Int.castRingHom ℚ)) M) :
    BinaryMatroids.Represents ((P * A).map (Int.castRingHom ℚ)) M := by
  let f := Int.castRingHom ℚ
  have hunit : IsUnit (P.map f) := hP.map f.mapMatrix
  let L := (P.map f).mulVecLin
  have he (j : J) : ((P * A).map f).col j = L ((A.map f).col j) := by
    ext i
    simp [L, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col, f]
  intro Z hZ
  rw [hrep Z hZ]
  change LinearIndependent ℚ (fun j : Z ↦ (A.map f).col j.val) ↔
    LinearIndependent ℚ (fun j : Z ↦ ((P * A).map f).col j.val)
  have hj : Function.Injective L := Matrix.mulVec_injective_of_isUnit hunit
  simp_rw [he]
  exact ⟨fun h ↦ h.map' L (LinearMap.ker_eq_bot.mpr hj), LinearIndependent.of_comp L⟩

/-- Basis coordinates after extending a basis of the first shore. The row IDs
are the positions in the selected basis. -/
structure ShoreTableau (A : Matrix (Fin r) (Fin m) ℤ) (M : Matroid (Fin m))
    (X : Finset (Fin m)) where
  basisLabel : Fin r ↪ Fin m
  table : Matrix (Fin r) (Fin m) ℤ
  units : table.submatrix id basisLabel = 1
  lower_zero : ∀ i, basisLabel i ∉ X → ∀ j ∈ X, table i j = 0
  tu : Polyhedra.TotallyUnimodular table
  represents : BinaryMatroids.Represents (table.map (Int.castRingHom ℚ)) M
  kernel : ∀ z, A *ᵥ z = 0 ↔ table *ᵥ z = 0
  binary_kernel : ∀ z, (A.map (Int.castRingHom (ZMod 2))) *ᵥ z = 0 ↔
    (table.map (Int.castRingHom (ZMod 2))) *ᵥ z = 0

private theorem kernel_mul_unit {K J : Type} [CommRing K] [Fintype J]
    {P : Matrix (Fin r) (Fin r) K} (hP : IsUnit P) (A : Matrix (Fin r) J K) (z : J → K) :
    A *ᵥ z = 0 ↔ (P * A) *ᵥ z = 0 := by
  rw [← mulVec_mulVec]
  simpa only [mulVec_zero] using ((Matrix.mulVec_injective_of_isUnit hP).eq_iff (a := A *ᵥ z) (b := 0)).symm

end Coordinates

section SplitRanks

open Set Submodule

/-- Multiplication on the right by this matrix selects the indicated columns. -/
private def columnSelector {J I K : Type} [DecidableEq J] [Zero K] [One K]
    (b : I → J) : Matrix J I K := fun j i ↦ if j = b i then 1 else 0

private theorem mul_columnSelector {J I H K : Type} [DecidableEq J] [Fintype J] [Semiring K]
    (A : Matrix H J K) (b : I → J) : A * columnSelector b = A.submatrix id b := by
  ext i j
  change (∑ k, A i k * (if k = b j then (1 : K) else 0)) = A i (b j)
  simp [mul_ite]

/-- The old lower unit columns can correct the lower part of an arbitrary image
without changing its upper part. This adds exactly the number of lower rows to rank. -/
theorem rank_fromRows_units {J : Type} [Fintype J] {K : Type} [Field K]
    (C : Matrix (Fin p) J K) (E : Matrix (Fin q) J K) (b : Fin q → J)
    (hc : C.submatrix id b = 0) (he : E.submatrix id b = 1) :
    (C.fromRows E).rank = C.rank + q := by
  classical
  let W : Matrix J (Fin q) K := columnSelector b
  have cw : C * W = 0 := (mul_columnSelector _ _).trans hc
  have ew : E * W = 1 := (mul_columnSelector _ _).trans he
  let L := C.mulVecLin.rangeRestrict.prod E.mulVecLin
  have hsur : Function.Surjective L := by
    rintro ⟨⟨v, x, rfl⟩, y⟩
    let d := y - E *ᵥ x
    refine ⟨x + W *ᵥ d, Prod.ext (Subtype.ext ?_) ?_⟩
    · change C *ᵥ (x + W *ᵥ d) = C *ᵥ x
      simp [mulVec_add, mulVec_mulVec, cw]
    · change E *ᵥ (x + W *ᵥ d) = y
      simp [mulVec_add, mulVec_mulVec, ew, d]
  have hk : LinearMap.ker L = LinearMap.ker (C.fromRows E).mulVecLin := by
    ext x
    change (⟨C *ᵥ x, _⟩, E *ᵥ x) = (0 : LinearMap.range C.mulVecLin × _) ↔
      C.fromRows E *ᵥ x = 0
    rw [fromRows_mulVec, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₁' := congrArg Subtype.val h₁
      change C *ᵥ x = 0 at h₁'
      ext (i | j) <;> simp [h₁', h₂]
    · intro h
      exact ⟨Subtype.ext (funext fun i ↦ congrFun h (.inl i)),
        funext fun i ↦ congrFun h (.inr i)⟩
  have h₁ := L.finrank_range_add_finrank_ker
  have h₂ := (C.fromRows E).mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hk] at h₁
  exact Nat.add_right_cancel (h₂.trans h₁.symm)

end SplitRanks

section Blocks

open Set Submodule

/-- Split the label type into the elements selected by a mask and the other labels. -/
def partitionEquiv {n : ℕ} (X : Finset (Fin n)) : ↥X ⊕ ↥(Xᶜ) ≃ Fin n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun j := if h : j ∈ X then .inl ⟨j, h⟩ else .inr ⟨j, Finset.mem_compl.mpr h⟩
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · simp [hi]
    · simp [Finset.mem_compl.mp hi]
  right_inv j := by by_cases hj : j ∈ X <;> simp [hj]

private theorem rank_on_shore {I : Type} [Fintype I] {K : Type} [Field K]
    (A : Matrix (Fin r) (Fin m) K) {M : Matroid (Fin m)} (h : BinaryMatroids.Represents A M)
    (e : I ≃ Fin r) (S : Finset (Fin m)) (hS : (S : Set (Fin m)) ⊆ M.E) :
    (A.submatrix e (Subtype.val : ↥S → Fin m)).rank = BinaryMatroids.rank M S := by
  let B := A.submatrix id (Subtype.val : ↥S → Fin m)
  have heq : A.submatrix e (Subtype.val : ↥S → Fin m) = B.submatrix e (Equiv.refl _) := rfl
  rw [heq, rank_submatrix, BinaryMatroids.rank_columns h hS, rank_eq_finrank_span_cols]
  rw [Set.image_eq_range A.col S]
  rfl

private theorem rank_with_units {J : Type} [Fintype J] {K : Type} [Field K]
    (D : Matrix (Fin p) J K) (b : Fin p → J) (h : D.submatrix id b = 1) : D.rank = p := by
  have hl := D.rank_submatrix_le id b
  rw [h, rank_one, Fintype.card_fin] at hl
  exact le_antisymm (by simpa using D.rank_le_card_height) hl

private theorem rank_above_zero {J : Type} [Fintype J] {K : Type} [Field K]
    (D : Matrix (Fin p) J K) : (D.fromRows (0 : Matrix (Fin q) J K)).rank = D.rank := by
  let L := D.fromRows (0 : Matrix (Fin q) J K)
  have hk : LinearMap.ker L.mulVecLin = LinearMap.ker D.mulVecLin := by
    ext x
    change D.fromRows (0 : Matrix (Fin q) J K) *ᵥ x = 0 ↔ D *ᵥ x = 0
    rw [fromRows_mulVec, zero_mulVec]
    exact ⟨fun h ↦ funext (fun i ↦ congrFun h (.inl i)),
      fun h ↦ funext (fun i ↦ by cases i <;> simp [h])⟩
  have hl := L.mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at hl
  exact Nat.add_right_cancel (hl.trans D.mulVecLin.finrank_range_add_finrank_ker.symm)

/-- Recover the original labels on a partitioned matrix. -/
def oldTable {I : Type} (X : Finset (Fin m)) (B : Matrix I (↥X ⊕ ↥(Xᶜ)) ℤ) :
    Matrix I (Fin m) ℤ := B.submatrix id (partitionEquiv X).symm

/-- The complete normal form uses only original column labels and unit basis
columns. The rank of the mixed block is the exact cut connectivity. -/
structure CutBlocks (A : Matrix (Fin r) (Fin m) ℤ) (M : Matroid (Fin m))
    (X : Finset (Fin m)) where
  topSize : ℕ
  bottomSize : ℕ
  D : Matrix (Fin topSize) ↥X ℤ
  C : Matrix (Fin topSize) ↥(Xᶜ) ℤ
  E : Matrix (Fin bottomSize) ↥(Xᶜ) ℤ
  xBasis : Fin topSize → ↥X
  yBasis : Fin bottomSize → ↥(Xᶜ)
  d_units : D.submatrix id xBasis = 1
  c_zero : C.submatrix id yBasis = 0
  e_units : E.submatrix id yBasis = 1
  tu : Polyhedra.TotallyUnimodular (fromBlocks D C 0 E)
  groundRank : BinaryMatroids.rank M M.E = topSize + bottomSize
  ranks : ∀ (Z : Set (Fin m)) [Fintype Z], BinaryMatroids.rank M Z =
    (((oldTable X (fromBlocks D C 0 E)).map (Int.castRingHom ℚ)).submatrix id
      (Subtype.val : Z → Fin m)).rank
  cutRank : (C.map (Int.castRingHom ℚ)).rank = BinaryMatroids.connectivity M X
  kernel : ∀ z : Fin m → ℤ, A *ᵥ z = 0 ↔
    D *ᵥ (fun j ↦ z j.val) + C *ᵥ (fun j ↦ z j.val) = 0 ∧ E *ᵥ (fun j ↦ z j.val) = 0
  binary_kernel : ∀ z : Fin m → ZMod 2, (A.map (Int.castRingHom (ZMod 2))) *ᵥ z = 0 ↔
    (D.map (Int.castRingHom (ZMod 2))) *ᵥ (fun j ↦ z j.val) +
    (C.map (Int.castRingHom (ZMod 2))) *ᵥ (fun j ↦ z j.val) = 0 ∧
    (E.map (Int.castRingHom (ZMod 2))) *ᵥ (fun j ↦ z j.val) = 0

private theorem splitKernel {I K : Type} [Semiring K]
    {X : Finset (Fin m)} (D : Matrix (Fin p) ↥X K) (C : Matrix (Fin p) ↥(Xᶜ) K)
    (E : Matrix (Fin q) ↥(Xᶜ) K) (T : Matrix I (Fin m) K)
    (rows : Fin p ⊕ Fin q ≃ I)
    (ht : T.submatrix rows (partitionEquiv X) = fromBlocks D C 0 E) (z : Fin m → K) :
    T *ᵥ z = 0 ↔ D *ᵥ (fun j ↦ z j.val) + C *ᵥ (fun j ↦ z j.val) = 0 ∧
      E *ᵥ (fun j ↦ z j.val) = 0 := by
  have f := submatrix_mulVec_equiv T (z ∘ partitionEquiv X) rows (partitionEquiv X)
  rw [ht, fromBlocks_mulVec] at f
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, zero_mulVec, zero_add] at f
  constructor
  · intro hz
    rw [hz] at f
    exact ⟨funext fun i ↦ congrFun f (.inl i), funext fun i ↦ congrFun f (.inr i)⟩
  · rintro ⟨hu, hl⟩
    ext i
    obtain ⟨j, rfl⟩ := rows.surjective i
    cases j with
    | inl a => exact (congrFun f (.inl a)).symm.trans (congrFun hu a)
    | inr a => exact (congrFun f (.inr a)).symm.trans (congrFun hl a)

/-- The order on both parts of the tableau is inherited from the original row IDs. -/
def topRows {A : Matrix (Fin r) (Fin m) ℤ} {M : Matroid (Fin m)} {X : Finset (Fin m)}
    (T : ShoreTableau A M X) := Finset.univ.filter (fun i ↦ T.basisLabel i ∈ X)

noncomputable def blocksFromTableau {M : Matroid (Fin m)} {A : Matrix (Fin r) (Fin m) ℤ}
    {X : Finset (Fin m)} (hA : FullRowRankTU A) (hM : RepresentsAll A M)
    (T : ShoreTableau A M X) : CutBlocks A M X := by
  classical
  let H := topRows T
  let e := (H.orderIsoOfFin rfl).toEquiv
  let g := (Hᶜ.orderIsoOfFin rfl).toEquiv
  let rows := (e.sumCongr g).trans (partitionEquiv H)
  let D := T.table.submatrix (fun i ↦ (e i).val) (Subtype.val : ↥X → _)
  let C := T.table.submatrix (fun i ↦ (e i).val) (Subtype.val : ↥(Xᶜ) → _)
  let E := T.table.submatrix (fun i ↦ (g i).val) (Subtype.val : ↥(Xᶜ) → _)
  have eh (i) : T.basisLabel (e i).val ∈ X := (Finset.mem_filter.mp (e i).property).2
  have gh (i) : T.basisLabel (g i).val ∉ X := by simpa [H,topRows] using (g i).property
  let xb (i) : ↥X := ⟨_, eh i⟩
  let yb (i) : ↥(Xᶜ) := ⟨_, Finset.mem_compl.mpr (gh i)⟩
  have eqTu (i j) : T.table i (T.basisLabel j) = if i = j then 1 else 0 := by
    simpa only [submatrix_apply, id_eq, Matrix.one_apply] using congrFun (congrFun T.units i) j
  have hd : D.submatrix id xb = 1 := by
    ext i j
    change T.table (e i).val (T.basisLabel (e j).val) = _
    simp [eqTu, Matrix.one_apply, Subtype.val_inj, Equiv.apply_eq_iff_eq]
  have hc : C.submatrix id yb = 0 := by
    ext i j
    change T.table (e i).val (T.basisLabel (g j).val) = 0
    rw [eqTu, if_neg]
    intro h
    exact gh j (h ▸ eh i)
  have he : E.submatrix id yb = 1 := by
    ext i j
    change T.table (g i).val (T.basisLabel (g j).val) = _
    simp [eqTu, Matrix.one_apply, Subtype.val_inj, Equiv.apply_eq_iff_eq]
  have ht : T.table.submatrix rows (partitionEquiv X) = fromBlocks D C 0 E := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact T.lower_zero _ (gh i) _ j.property
    · rfl
  refine ⟨_, _, D, C, E, xb, yb, hd, hc, he, ht ▸ T.tu.submatrix _ _, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : H.card + Hᶜ.card = r := by simpa using Fintype.card_congr rows
    rw [hs, BinaryMatroids.rank_columns hM.2 Subset.rfl, hM.1, image_univ, ← rank_eq_finrank_span_cols]
    exact hA.2
  · intro Z _
    let f := Int.castRingHom ℚ
    have heq : oldTable X (fromBlocks D C 0 E) = T.table.submatrix rows id := by
      rw [← ht]
      ext i j
      exact congrArg (T.table (rows i)) ((partitionEquiv X).apply_symm_apply j)
    rw [heq, BinaryMatroids.rank_columns T.represents (hM.1 ▸ subset_univ Z), image_eq_range]
    let N := (T.table.map f).submatrix id (Subtype.val : Z → _)
    change _ = (N.submatrix rows (Equiv.refl _)).rank
    rw [rank_submatrix, rank_eq_finrank_span_cols]
    rfl
  · let f := Int.castRingHom ℚ
    have hx : (X : Set _) ⊆ M.E := hM.1 ▸ subset_univ _
    have hy : ((Xᶜ : Finset _) : Set _) ⊆ M.E := hM.1 ▸ subset_univ _
    have hx' := rank_on_shore _ T.represents rows X hx
    have hy' := rank_on_shore _ T.represents rows Xᶜ hy
    have hxrep : (T.table.map f).submatrix rows (Subtype.val : ↥X → _) =
        (D.map f).fromRows (0 : Matrix (Fin Hᶜ.card) ↥X ℚ) := by
      ext (i | i) j
      · rfl
      · change f (T.table (g i).val j.val) = 0
        simp [T.lower_zero _ (gh i) _ j.property]
    have hyrep : (T.table.map f).submatrix rows (Subtype.val : ↥(Xᶜ) → _) =
        (C.map f).fromRows (E.map f) := by ext (i | i) j <;> rfl
    have castUnits {a b : ℕ} {J : Type} (V : Matrix (Fin a) J ℤ) (l : Fin b → J)
        (W : Matrix (Fin a) (Fin b) ℤ) (hs : V.submatrix id l = W) :
        (V.map f).submatrix id l = W.map f := congrArg (Matrix.map · f) hs
    rw [hxrep, rank_above_zero, rank_with_units _ xb (by simpa [f] using castUnits D xb 1 hd)] at hx'
    rw [hyrep, rank_fromRows_units _ _ yb (by simpa [f] using castUnits C yb 0 hc)
      (by simpa [f] using castUnits E yb 1 he)] at hy'
    have hr : BinaryMatroids.rank M M.E = r := by
      rw [BinaryMatroids.rank_columns hM.2 Subset.rfl, hM.1, image_univ, ← rank_eq_finrank_span_cols]
      exact hA.2
    have hsum : H.card + Hᶜ.card = r := by simpa using Fintype.card_congr rows
    have hcompl : M.E \ (X : Set _) = ↑(Xᶜ : Finset _) := by ext j; simp [hM.1]
    unfold BinaryMatroids.connectivity
    rw [hcompl, ← hx', ← hy', hr]
    change (C.map f).rank = H.card + ((C.map f).rank + Hᶜ.card) - r
    omega
  · intro z
    exact (T.kernel z).trans (splitKernel D C E T.table rows ht z)
  · intro z
    let f := Int.castRingHom (ZMod 2)
    apply (T.binary_kernel z).trans
    apply splitKernel (D.map f) (C.map f) (E.map f) _ rows
    have hmap := congrArg (Matrix.map · f) ht
    change ((T.table.submatrix rows (partitionEquiv X)).map f) = _
    rw [ht]
    ext (i | i) (j | j) <;> simp [fromBlocks, f]

end Blocks

section Factors

open Set

/-- In rank one every two-by-two determinant vanishes, even when a row or
column selector has a repeated label. -/
private theorem rank_one_minor {I J : Type} [Fintype J] (C : Matrix I J ℤ)
    (hr : (C.map (Int.castRingHom ℚ)).rank = 1) (i k : I) (j l : J) :
    C i j * C k l = C i l * C k j := by
  let Q := C.map (Int.castRingHom ℚ)
  let P := Q.submatrix ![i,k] ![j,l]
  have hn : P.det = 0 := by
    by_contra hn
    have h₂ := Matrix.rank_of_det_ne_zero hn
    have h₁ := Q.rank_submatrix_le ![i,k] ![j,l]
    change P.rank ≤ Q.rank at h₁
    rw [h₂, Fintype.card_fin, hr] at h₁
    omega
  rw [det_fin_two] at hn
  change (C i j : ℚ) * (C k l : ℚ) - (C i l : ℚ) * (C k j : ℚ) = 0 at hn
  exact_mod_cast sub_eq_zero.mp hn

private theorem exists_nonzero_entry {I J : Type} [Fintype J] (C : Matrix I J ℤ)
    (hr : (C.map (Int.castRingHom ℚ)).rank ≠ 0) : ∃ i j, C i j ≠ 0 := by
  by_contra! hz
  have hh : C = 0 := Matrix.ext hz
  simp [hh] at hr

/-- The rank-one coupling uses the pivot row as the transmitted coordinate.
Normalizing the selected column to be 1 at the pivot row requires only its sign. -/
private theorem one_interface_at {A : Matrix (Fin r) (Fin m) ℤ} {M : Matroid (Fin m)}
    {X : Finset (Fin m)} (B : CutBlocks A M X) (hcut : BinaryMatroids.connectivity M X = 1)
    (i : Fin B.topSize) (j : ↥(Xᶜ)) (hn : B.C i j ≠ 0) :
    let U : Matrix (Fin B.topSize) (Fin 1) ℤ := fun k _ ↦ B.C k j * B.C i j
    let V : Matrix (Fin 1) ↥(Xᶜ) ℤ := fun _ ↦ B.C i
    B.C = U * V ∧ V.submatrix id B.yBasis = 0 ∧ U i 0 = 1 ∧
      Polyhedra.TotallyUnimodular (leftBlock B.D U (1 : Matrix (Fin 1) (Fin 1) ℤ)).matrix ∧
      Polyhedra.TotallyUnimodular (rightBlock V B.E (1 : Matrix (Fin 1) (Fin 1) ℤ)).matrix := by
  have hr := B.cutRank.trans hcut
  have ht : B.C.IsTotallyUnimodular := B.tu.submatrix Sum.inl Sum.inr
  have hu : IsUnit (B.C i j) := by
    obtain ⟨t, hv⟩ := ht.apply i j
    rw [← hv] at hn ⊢
    cases t <;> simp at hn ⊢
  obtain ⟨v, hv⟩ := hu
  have hvv : (v : ℤ) * v = 1 := by
    rcases Int.isUnit_iff.mp v.isUnit with h | h <;> simp [h]
  let U : Matrix (Fin B.topSize) (Fin 1) ℤ := fun k _ ↦ B.C k j * v
  let V : Matrix (Fin 1) ↥(Xᶜ) ℤ := fun _ ↦ B.C i
  dsimp only
  have hU : (fun k (_ : Fin 1) ↦ B.C k j * B.C i j) = U := by ext k a; change _ = _ * (v : ℤ); rw [hv]
  rw [hU]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext k l
    have he := rank_one_minor B.C hr k i l j
    change B.C k l = ∑ a : Fin 1, (B.C k j * (v : ℤ)) * B.C i l
    rw [Fin.sum_univ_one]
    calc
      B.C k l = B.C k l * ((v : ℤ) * v) := by rw [hvv, mul_one]
      _ = (B.C k l * B.C i j) * v := by rw [← hv]; ring
      _ = _ := by rw [he]; ring
  · ext _ l
    exact congrFun (congrFun B.c_zero i) l
  · change B.C i j * B.C i j = 1
    rwa [← hv]
  · let G := fromBlocks B.D B.C 0 B.E
    let g : ↥X ⊕ Fin 1 → ↥X ⊕ ↥(Xᶜ) := Sum.map id (fun _ ↦ j)
    let sgn : ↥X ⊕ Fin 1 → ℤˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ v)
    have ht' := Polyhedra.tu_signs (B.tu.submatrix Sum.inl g) (fun _ ↦ 1) sgn
    change Polyhedra.TotallyUnimodular (B.D.fromCols (U * 1))
    rw [Matrix.mul_one]
    have heq : B.D.fromCols U = (fun a l ↦ ((1 : ℤˣ) : ℤ) * G.submatrix Sum.inl g a l * (sgn l : ℤ)) := by
      ext a (l | l) <;> simp [U, G, g, sgn, fromBlocks, fromCols]
    rw [heq]
    exact ht'
  · let g : ↥(Xᶜ) ⊕ Fin 1 → ↥X ⊕ ↥(Xᶜ) := Sum.elim Sum.inr (fun _ ↦ Sum.inl (B.xBasis i))
    let f : Fin 1 ⊕ Fin B.bottomSize → Fin B.topSize ⊕ Fin B.bottomSize :=
      Sum.elim (fun _ ↦ Sum.inl i) Sum.inr
    have hid : B.D i (B.xBasis i) = 1 := by
      simpa [Matrix.one_apply] using
        congrFun (congrFun B.d_units i) i
    have hh : fromBlocks V (1 : Matrix (Fin 1) (Fin 1) ℤ) B.E 0 =
        (fromBlocks B.D B.C 0 B.E).submatrix f g := by
      ext (a | a) (l | l) <;> simp [fromBlocks, V, f, g, hid, Matrix.one_apply] <;> simp [Subsingleton.elim a l]
    change Polyhedra.TotallyUnimodular ((fromBlocks V 1 B.E 0).submatrix finSumFinEquiv.symm id)
    rw [hh]
    exact (B.tu.submatrix f g).submatrix _ _

/-- Rational rank of the old columns of a factor, in the row order on the output tape. -/
def oldMatrix {X : Finset (Fin m)} (L : Factor X s) : Matrix (Fin L.rows) ↥X ℤ :=
  L.matrix.submatrix id Sum.inl

theorem oldRank_leftBlock {A : Matrix (Fin r) (Fin m) ℤ} {M : Matroid (Fin m)}
    {X : Finset (Fin m)} (B : CutBlocks A M X) (U : Matrix (Fin B.topSize) (Fin h) ℤ)
    (F : Matrix (Fin h) (Fin s) ℤ) :
    ((oldMatrix (leftBlock B.D U F)).map (Int.castRingHom ℚ)).rank = B.topSize := by
  apply rank_with_units _ B.xBasis
  have he := congrArg (Matrix.map · (Int.castRingHom ℚ)) B.d_units
  change (B.D.submatrix id B.xBasis).map (Int.castRingHom ℚ) = 1
  simpa using he

theorem oldRank_rightBlock {A : Matrix (Fin r) (Fin m) ℤ} {M : Matroid (Fin m)}
    {X : Finset (Fin m)} (B : CutBlocks A M X) (U : Matrix (Fin B.topSize) (Fin h) ℤ)
    (V : Matrix (Fin h) ↥(Xᶜ) ℤ) (F : Matrix (Fin h) (Fin s) ℤ)
    (huv : B.C = U * V) (hv : V.submatrix id B.yBasis = 0) (hc : BinaryMatroids.connectivity M X = h) :
    ((oldMatrix (rightBlock V B.E F)).map (Int.castRingHom ℚ)).rank = h + B.bottomSize := by
  let f := Int.castRingHom ℚ
  have hV : (V.map f).rank = h := by
    have hr := B.cutRank.trans hc
    change (B.C.map f).rank = h at hr
    rw [huv, Matrix.map_mul] at hr
    exact le_antisymm (by simpa using (V.map f).rank_le_card_height)
      (hr.ge.trans (rank_mul_le_right (U.map f) (V.map f)))
  have heq : ((oldMatrix (rightBlock V B.E F)).map f) =
      ((V.map f).fromRows (B.E.map f)).submatrix finSumFinEquiv.symm (Equiv.refl _) := by
    ext i j
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    cases a <;> simp [oldMatrix, rightBlock, fromBlocks, f]
  calc
    _ = ((V.map f).fromRows (B.E.map f)).rank :=
      (congrArg (fun Z : Matrix (Fin (h + B.bottomSize)) ↥(Xᶜ) ℚ ↦ Z.rank) heq).trans (rank_submatrix ..)
    _ = h + B.bottomSize := ?_
  rw [rank_fromRows_units _ _ B.yBasis, hV]
  · change (V.submatrix id B.yBasis).map f = 0
    rw [hv]
    simp [f]
  · change (B.E.submatrix id B.yBasis).map f = 1
    rw [B.e_units]
    simp [f]

theorem fullRank_of_oldRank {X : Finset (Fin m)} (L : Factor X s)
    (hL : Polyhedra.TotallyUnimodular L.matrix)
    (hr : ((oldMatrix L).map (Int.castRingHom ℚ)).rank = L.rows) : FullRowRankTU L.matrix := by
  refine ⟨hL, le_antisymm (by simpa using (L.matrix.map (Int.castRingHom ℚ)).rank_le_card_height) ?_⟩
  exact hr.ge.trans ((L.matrix.map (Int.castRingHom ℚ)).rank_submatrix_le id (Sum.inl : ↥X → ↥X ⊕ Fin s))

end Factors

section Labels

open Set
open scoped symmDiff

private abbrev F₂ := ZMod 2
private abbrev binaryMatrix {J : Type} (A : Matrix (Fin r) J ℤ) :=
  A.map (Int.castRingHom F₂)

private theorem binary_one {x : F₂} (h : x ≠ 0) : x = 1 :=
  (by decide : ∀ u : F₂, u ≠ 0 → u = 1) x h

private theorem binary_eq_of_ne_zero_iff {x y : F₂} (h : x ≠ 0 ↔ y ≠ 0) : x = y := by
  by_cases hx : x = 0
  · exact hx.trans (by simpa [hx, eq_comm] using not_congr h)
  · rw [binary_one hx, binary_one (h.mp hx)]

/-- An injective relabelling can extend the representing columns by zero
off the image of the embedding. -/
private noncomputable def extendColumns {I J K : Type} [Zero K]
    (A : Matrix (Fin r) I K) (f : I ↪ J) : Matrix (Fin r) J K :=
  fun i ↦ Function.extend f (A i) 0

private theorem extendColumns_at {I J K : Type} [Zero K] (A : Matrix (Fin r) I K)
    (f : I ↪ J) (x : I) : (extendColumns A f).col (f x) = A.col x :=
  funext (fun i ↦ f.injective.extend_apply (A i) 0 x)

private theorem represents_embed {I J K : Type} [Field K] (A : Matrix (Fin r) I K)
    (f : I ↪ J) {M : Matroid I} (h : BinaryMatroids.Represents A M) :
    BinaryMatroids.Represents (extendColumns A f) (M.mapEmbedding f) := by
  classical
  intro Z hZ
  have hz : Z ⊆ range f := hZ.trans (image_subset_range _ _)
  have hground : f ⁻¹' Z ⊆ M.E := by
    intro i hi
    exact (f.injective.mem_set_image).mp (hZ hi)
  rw [Matroid.mapEmbedding_indep_iff, and_iff_left hz, h _ hground]
  let S := f ⁻¹' Z
  have he : f '' S = Z := image_preimage_eq_iff.mpr hz
  change LinearIndepOn K A.col S ↔ _
  conv_rhs => rw [← he]
  apply linearIndependent_equiv' (Equiv.Set.imageOfInjOn f S f.injective.injOn)
  exact funext (fun i ↦ extendColumns_at A f i.val)

open scoped Classical in
private noncomputable def setSum {I V : Type} [Fintype I] [AddCommMonoid V] (w : I → V) (S : Set I) :=
  ∑ j ∈ Finset.univ.filter (fun i ↦ i ∈ S), w j

private theorem toFinset_sum_eq {I V : Type} [Fintype I] [AddCommMonoid V] (w : I → V) (S : Set I)
    [Fintype S] : ∑ j ∈ S.toFinset, w j = setSum w S := by
  classical
  apply Finset.sum_congr _ fun _ _ ↦ rfl
  ext
  simp

private theorem action_eq_support_sum {I : Type} [Fintype I] (A : Matrix (Fin r) I F₂)
    (v : I → F₂) : A *ᵥ v = setSum A.col (Function.support v) := by
  classical
  rw [setSum, Finset.sum_filter]
  ext i
  simp only [mulVec, dotProduct, Finset.sum_apply, ite_apply, Pi.zero_apply, Matrix.col_apply, Function.mem_support]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j = 0
  · simp [h]
  · simp [binary_one h]

/-- The cycles on a common ambient label type carry exactly the embedded binary
kernel supports, including the empty support. -/
private theorem embedded_cycles {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix (Fin r) I F₂) {M : Matroid I} (hE : M.E = univ) (hA : BinaryMatroids.Represents A M)
    (f : I ↪ J) (C : Set J) :
    BinaryMatroids.IsCycle (M.mapEmbedding f) C ↔
      ∃ v : I → F₂, A *ᵥ v = 0 ∧ C = f '' Function.support v := by
  classical
  rw [BinaryMatroids.binaryCycles _ _ _ (represents_embed A f hA) C, Matroid.mapEmbedding_ground_eq,
    hE, image_univ, toFinset_sum_eq]
  have sum_image (S : Set I) :
      setSum (extendColumns A f).col (f '' S) = setSum A.col S := by
    rw [← toFinset_sum_eq, ← toFinset_sum_eq A.col S]
    have he : (f '' S).toFinset = S.toFinset.map f := by ext; simp
    rw [he, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ extendColumns_at .. 
  constructor
  · rintro ⟨hsub, hsum⟩
    let S := f ⁻¹' C
    have he : f '' S = C := image_preimage_eq_iff.mpr hsub
    let v : I → F₂ := S.indicator (fun _ ↦ 1)
    have hv : Function.support v = S := by ext i; by_cases h : i ∈ S <;> simp [v, h, Function.mem_support]
    refine ⟨v, ?_, hv ▸ he.symm⟩
    rw [action_eq_support_sum, hv, ← sum_image, he]
    exact hsum
  · rintro ⟨v, hv, rfl⟩
    refine ⟨image_subset_range _ _, ?_⟩
    rw [sum_image, ← action_eq_support_sum A v, hv]

private def commonLabels (m s : ℕ) : Set (Fin m ⊕ Fin s) := range Sum.inr

private theorem factorLabels_range {X : Finset (Fin m)} :
    range (factorLabels (s := s) X) = Sum.inl '' (X : Set (Fin m)) ∪ commonLabels m s := by
  ext a
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact Or.inl ⟨_, i.property, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨.inl ⟨i, hi⟩, rfl⟩
    · exact ⟨.inr j, rfl⟩

private theorem shared_labels (X : Finset (Fin m)) :
    range (factorLabels (s := s) X) ∩ range (factorLabels Xᶜ) = commonLabels m s := by
  rw [factorLabels_range, factorLabels_range]
  ext (i | j) <;> simp [commonLabels]

private theorem surviving_labels (X : Finset (Fin m)) :
    range (factorLabels (s := s) X) ∆ range (factorLabels Xᶜ) =
      range (Sum.inl : Fin m → Fin m ⊕ Fin s) := by
  rw [factorLabels_range, factorLabels_range]
  ext (i | j) <;> simp [commonLabels, Set.symmDiff_def, Classical.em]

private def labelledSupport (X : Finset (Fin m)) (v : ↥X ⊕ Fin s → F₂) :
    Set (Fin m ⊕ Fin s) := factorLabels X '' Function.support v

private theorem fresh_mem_support {X : Finset (Fin m)} (v : ↥X ⊕ Fin s → F₂) (j : Fin s) :
    Sum.inr j ∈ labelledSupport X v ↔ v (.inr j) ≠ 0 := by
  change factorLabels X (.inr j) ∈ factorLabels X '' Function.support v ↔ .inr j ∈ Function.support v
  exact (factorLabels X).injective.mem_set_image

private theorem old_mem_support {X : Finset (Fin m)} (v : ↥X ⊕ Fin s → F₂) (j : Fin m) :
    Sum.inl j ∈ labelledSupport X v ↔ ∃ h : j ∈ X, v (.inl ⟨j, h⟩) ≠ 0 := by
  constructor
  · rintro ⟨i | k, h, he⟩
    · cases Sum.inl.inj (show Sum.inl i.val = Sum.inl j from he)
      exact ⟨i.property, h⟩
    · cases he
  · rintro ⟨h, hv⟩
    exact ⟨.inl ⟨j, h⟩, hv, rfl⟩

private abbrev shoreVector (X : Finset (Fin m)) (z : Fin m → F₂) (t : Fin s → F₂) :
    ↥X ⊕ Fin s → F₂ := Sum.elim (fun i ↦ z i.val) t

private theorem support_traces (X : Finset (Fin m)) (z : Fin m → F₂) (t : Fin s → F₂) :
    labelledSupport X (shoreVector X z t) ∩ commonLabels m s =
      labelledSupport Xᶜ (shoreVector Xᶜ z t) ∩ commonLabels m s := by
  ext (i | j) <;> simp [commonLabels, fresh_mem_support, shoreVector]

private theorem support_symmDiff (X : Finset (Fin m)) (z : Fin m → F₂) (t : Fin s → F₂) :
    labelledSupport X (shoreVector X z t) ∆ labelledSupport Xᶜ (shoreVector Xᶜ z t) =
      Sum.inl '' Function.support z := by
  ext (i | j)
  · by_cases hi : i ∈ X <;> simp [Set.symmDiff_def, old_mem_support, hi, shoreVector, Function.mem_support]
  · simp [Set.symmDiff_def, fresh_mem_support, shoreVector]

/-- Modulo two the two factors may use exactly the same fresh vector.
This characterizes the symmetric difference of labelled cycles. -/
def BinaryGluing {X : Finset (Fin m)} (A : Matrix (Fin r) (Fin m) ℤ)
    (L : Factor X s) (R : Factor Xᶜ s) : Prop :=
  ∀ z : Fin m → F₂, binaryMatrix A *ᵥ z = 0 ↔ ∃ t : Fin s → F₂,
    binaryMatrix L.matrix *ᵥ shoreVector X z t = 0 ∧
    binaryMatrix R.matrix *ᵥ shoreVector Xᶜ z t = 0

theorem labelledSum_of_binaryGluing {k : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {M : Matroid (Fin m)} {X : Finset (Fin m)} (L : Factor X s) (R : Factor Xᶜ s)
    (hA : FullRowRankTU A) (hM : RepresentsAll A M)
    (hL : Polyhedra.TotallyUnimodular L.matrix) (hR : Polyhedra.TotallyUnimodular R.matrix)
    (hg : BinaryGluing A L R)
    (hp : ∀ ML MR, RepresentsAll L.matrix ML → RepresentsAll R.matrix MR →
      BinaryMatroids.ProperInterface k (ML.mapEmbedding (factorLabels X)) (MR.mapEmbedding (factorLabels Xᶜ))) :
    LabelledSum k M L R := by
  classical
  obtain ⟨ML, hl, _⟩ := BinaryMatroids.exists_column_matroid (L.matrix.map (Int.castRingHom ℚ)) univ
  obtain ⟨MR, hr, _⟩ := BinaryMatroids.exists_column_matroid (R.matrix.map (Int.castRingHom ℚ)) univ
  have ha₂ := (BinaryMatroids.tuReduction _ A hA.1 M).mp hM.2
  have hl₂ := (BinaryMatroids.tuReduction _ L.matrix hL ML).mp hl.2
  have hr₂ := (BinaryMatroids.tuReduction _ R.matrix hR MR).mp hr.2
  let fl := factorLabels (s := s) X
  let fr := factorLabels (s := s) Xᶜ
  let fm : Fin m ↪ Fin m ⊕ Fin s := Function.Embedding.inl
  have groundL : (ML.mapEmbedding fl).E = range fl := by simp [hl.1]
  have groundR : (MR.mapEmbedding fr).E = range fr := by simp [hr.1]
  have hshared : (ML.mapEmbedding fl).E ∩ (MR.mapEmbedding fr).E = commonLabels m s := by
    rw [groundL, groundR]
    exact shared_labels X
  refine ⟨ML, MR, hl, hr, ⟨_, _, represents_embed _ fl hl₂⟩,
    ⟨_, _, represents_embed _ fr hr₂⟩, hp ML MR hl hr, ⟨_, _, represents_embed _ fm ha₂⟩, ?_, ?_⟩
  · rw [groundL, groundR, surviving_labels, Matroid.mapEmbedding_ground_eq, hM.1, image_univ]
    rfl
  · intro C
    rw [embedded_cycles _ hM.1 ha₂ fm, hshared]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, hu⟩ := (hg z).mp hz
      refine ⟨labelledSupport X (shoreVector X z t), labelledSupport Xᶜ (shoreVector Xᶜ z t),
        (embedded_cycles _ hl.1 hl₂ fl _).mpr ⟨_, ht, rfl⟩,
        (embedded_cycles _ hr.1 hr₂ fr _).mpr ⟨_, hu, rfl⟩,
        support_traces X z t, (support_symmDiff X z t).symm⟩
    · rintro ⟨CL, CR, hCL, hCR, ht, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (embedded_cycles _ hl.1 hl₂ fl _).mp hCL
      obtain ⟨b, hb, rfl⟩ := (embedded_cycles _ hr.1 hr₂ fr _).mp hCR
      change labelledSupport X a ∩ commonLabels m s = labelledSupport Xᶜ b ∩ commonLabels m s at ht
      let t (j : Fin s) := a (.inr j)
      have htr (j : Fin s) : a (.inr j) = b (.inr j) := by
        apply binary_eq_of_ne_zero_iff
        have hmem := Set.ext_iff.mp ht (.inr j)
        simpa [fresh_mem_support, commonLabels] using hmem
      let z (i : Fin m) := if h : i ∈ X then a (.inl ⟨i, h⟩) else b (.inl ⟨i, Finset.mem_compl.mpr h⟩)
      have hza : shoreVector X z t = a := by
        ext (i | j)
        · simp [shoreVector, z, i.property]
        · rfl
      have hzb : shoreVector Xᶜ z t = b := by
        ext (i | j)
        · simp [shoreVector, z, Finset.mem_compl.mp i.property]
        · exact htr j
      refine ⟨z, (hg z).mpr ⟨t, hza ▸ ha, hzb ▸ hb⟩, ?_⟩
      exact hza ▸ hzb ▸ support_symmDiff X z t

end Labels

section BinaryBlocks

private theorem binary_vector_cancel {n : ℕ} (x y : Fin n → F₂) : x + y = 0 ↔ x = y := by
  have h : ∀ a b : F₂, a + b = 0 ↔ a = b := by decide
  exact ⟨fun e ↦ funext fun i ↦ (h ..).mp (congrFun e i),
    fun e ↦ funext fun i ↦ (h ..).mpr (congrFun e i)⟩

theorem binaryGluing_blocks {A : Matrix (Fin r) (Fin m) ℤ} {M : Matroid (Fin m)}
    {X : Finset (Fin m)} (B : CutBlocks A M X) (U : Matrix (Fin B.topSize) (Fin h) ℤ)
    (V : Matrix (Fin h) ↥(Xᶜ) ℤ) (F : Matrix (Fin h) (Fin s) ℤ)
    (huv : B.C = U * V) (hsur : Function.Surjective (binaryMatrix F).mulVec) :
    BinaryGluing A (leftBlock B.D U F) (rightBlock V B.E F) := by
  intro z
  let x (i : ↥X) := z i.val
  let y (j : ↥(Xᶜ)) := z j.val
  let f := Int.castRingHom F₂
  have hl (t : Fin s → F₂) : binaryMatrix (leftBlock B.D U F).matrix *ᵥ shoreVector X z t =
      (B.D.map f) *ᵥ x + (U.map f) *ᵥ ((F.map f) *ᵥ t) := by
    have hl' : binaryMatrix (leftBlock B.D U F).matrix =
        (B.D.map f).fromCols ((U * F).map f) := by ext i (j | j) <;> rfl
    calc
      _ = ((B.D.map f).fromCols ((U * F).map f)) *ᵥ Sum.elim x t := congrArg (· *ᵥ shoreVector X z t) hl'
      _ = _ := by rw [fromCols_mulVec_sumElim, Matrix.map_mul, ← mulVec_mulVec]
  have hr (t : Fin s → F₂) : binaryMatrix (rightBlock V B.E F).matrix *ᵥ shoreVector Xᶜ z t = 0 ↔
      (V.map f) *ᵥ y = (F.map f) *ᵥ t ∧ (B.E.map f) *ᵥ y = 0 := by
    let K := fromBlocks (V.map f) (F.map f) (B.E.map f) 0
    have eqn : binaryMatrix (rightBlock V B.E F).matrix =
        K.submatrix finSumFinEquiv.symm id := by
      ext i j
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      cases a <;> cases j <;> simp [rightBlock, K, binaryMatrix, fromBlocks, f]
    rw [eqn]
    have action (i : Fin h ⊕ Fin B.bottomSize) :
        (K.submatrix finSumFinEquiv.symm id *ᵥ shoreVector Xᶜ z t) (finSumFinEquiv i) =
          Sum.elim ((V.map f) *ᵥ y + (F.map f) *ᵥ t) ((B.E.map f) *ᵥ y) i := by
      change (fun j ↦ K (finSumFinEquiv.symm (finSumFinEquiv i)) j) ⬝ᵥ shoreVector Xᶜ z t = _
      rw [Equiv.symm_apply_apply]
      change (K *ᵥ shoreVector Xᶜ z t) i = _
      simp [K, fromBlocks_mulVec, shoreVector, y, Function.comp_def]
    rw [← binary_vector_cancel ((V.map f) *ᵥ y) ((F.map f) *ᵥ t)]
    constructor
    · intro hx
      exact ⟨funext fun i ↦ (action (.inl i)).symm.trans (congrFun hx _),
        funext fun i ↦ (action (.inr i)).symm.trans (congrFun hx _)⟩
    · rintro ⟨h₁, h₂⟩
      ext i
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
      cases a with
      | inl a => exact (action (.inl a)).trans (congrFun h₁ a)
      | inr a => exact (action (.inr a)).trans (congrFun h₂ a)
  rw [B.binary_kernel, huv, Matrix.map_mul, ← mulVec_mulVec]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨t, ht⟩ := hsur ((V.map f) *ᵥ y)
    exact ⟨t, (hl t).trans (ht ▸ h₁), (hr t).mpr ⟨ht.symm, h₂⟩⟩
  · rintro ⟨t, h₁, h₂⟩
    obtain ⟨he, hbot⟩ := (hr t).mp h₂
    exact ⟨he ▸ (hl t).symm.trans h₁, hbot⟩

private theorem binary_surjective_one :
    Function.Surjective (binaryMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ)).mulVec := by
  intro x
  exact ⟨x, by simp [binaryMatrix]⟩

private theorem binary_surjective_triangle :
    Function.Surjective (binaryMatrix triangleMatrix).mulVec := by
  intro x
  refine ⟨![x 0, x 1, 0], ?_⟩
  ext i
  fin_cases i <;> simp [binaryMatrix, triangleMatrix, mulVec, dotProduct, Fin.sum_univ_three]

end BinaryBlocks

section Interfaces

open Set

private theorem factor_card {X : Finset (Fin m)} {L : Factor X s}
    {ML : Matroid (↥X ⊕ Fin s)} (hl : RepresentsAll L.matrix ML) :
    (ML.mapEmbedding (factorLabels X)).E.ncard = X.card + s := by
  rw [Matroid.mapEmbedding_ground_eq, hl.1, image_univ,
    ncard_range_of_injective (factorLabels X).injective, Nat.card_eq_fintype_card]
  simp

/-- A full rank restriction to the old labels supplies a basis disjoint from
the entire shared set, including after relabelling to the common ground. -/
private theorem coindep_fresh {X : Finset (Fin m)} (L : Factor X s)
    {ML : Matroid (↥X ⊕ Fin s)} (hl : RepresentsAll L.matrix ML)
    (hr : ((oldMatrix L).map (Int.castRingHom ℚ)).rank = L.rows) :
    (ML.mapEmbedding (factorLabels X)).Coindep (commonLabels m s) := by
  classical
  let S : Set (↥X ⊕ Fin s) := range Sum.inl
  let Q := L.matrix.map (Int.castRingHom ℚ)
  have hS : S ⊆ ML.E := hl.1 ▸ subset_univ _
  have hold : BinaryMatroids.rank ML S = L.rows := by
    rw [BinaryMatroids.rank_columns hl.2 hS]
    change Module.finrank ℚ (Submodule.span ℚ (Q.col '' range Sum.inl)) = _
    rw [← Set.range_comp]
    exact (rank_eq_finrank_span_cols ((oldMatrix L).map (Int.castRingHom ℚ))).symm.trans hr
  have htotal : BinaryMatroids.rank ML ML.E ≤ L.rows := by
    rw [BinaryMatroids.rank_columns hl.2 Subset.rfl, hl.1, image_univ, ← rank_eq_finrank_span_cols]
    exact Q.rank_le_card_height.trans (by simp)
  have hsp : ML.Spanning S := by
    apply (Matroid.spanning_iff_eRk_le hS).mpr
    rw [← Matroid.eRk_ground, ← BinaryMatroids.cast_rank, ← BinaryMatroids.cast_rank]
    exact_mod_cast htotal.trans_eq hold.symm
  obtain ⟨B, hB, hb⟩ := (Matroid.spanning_iff_exists_isBase_subset hS).mp hsp
  apply Matroid.coindep_iff_exists'.mpr
  refine ⟨⟨_, hB.mapEmbedding (factorLabels X), ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := hj
    obtain ⟨k, hk⟩ := hb hi
    exact ⟨⟨i, hB.subset_ground hi, rfl⟩, by rw [← hk]; rintro ⟨_, he⟩; cases he⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨.inr j, hl.1 ▸ mem_univ _, rfl⟩

private theorem fresh_not_coloop {J : Type} {M : Matroid J} {S : Set J} (hs : M.Coindep S)
    {e : J} (he : e ∈ S) : ¬ M.IsColoop e := by
  obtain ⟨B, hB, hdis⟩ := hs.exists_isBase_subset_compl
  exact fun h ↦ (hdis (h.mem_of_isBase hB)).2 he

private theorem fresh_not_loop {X : Finset (Fin m)} (L : Factor X s) {ML : Matroid (↥X ⊕ Fin s)}
    (hML : RepresentsAll L.matrix ML) (j : Fin s) (hn : (L.matrix.map (Int.castRingHom ℚ)).col (.inr j) ≠ 0) :
    ¬ (ML.mapEmbedding (factorLabels X)).IsLoop (.inr j) := by
  have hi := (hML.2 {Sum.inr j} (hML.1 ▸ subset_univ _)).mpr
    ((linearIndepOn_singleton_iff ℚ).mpr hn)
  exact fun h ↦ hi.isNonloop.not_isLoop (Matroid.mapEmbedding_isLoop_iff.mp
    (show (ML.mapEmbedding (factorLabels X)).IsLoop (factorLabels X (.inr j)) from h))

private theorem proper_singleton {X : Finset (Fin m)} (L : Factor X 1) (R : Factor Xᶜ 1)
    {ML : Matroid (↥X ⊕ Fin 1)} {MR : Matroid (↥(Xᶜ) ⊕ Fin 1)}
    (hl : RepresentsAll L.matrix ML) (hr : RepresentsAll R.matrix MR)
    (hsize : 2 ≤ X.card ∧ 2 ≤ Xᶜ.card)
    (hlo : ((oldMatrix L).map (Int.castRingHom ℚ)).rank = L.rows)
    (hro : ((oldMatrix R).map (Int.castRingHom ℚ)).rank = R.rows)
    (hln : (L.matrix.map (Int.castRingHom ℚ)).col (.inr 0) ≠ 0)
    (hrn : (R.matrix.map (Int.castRingHom ℚ)).col (.inr 0) ≠ 0) :
    BinaryMatroids.ProperInterface 2 (ML.mapEmbedding (factorLabels X)) (MR.mapEmbedding (factorLabels Xᶜ)) := by
  have hc : commonLabels m 1 = {Sum.inr 0} := by
    ext (i | j)
    · simp [commonLabels]
    · simp [commonLabels, Subsingleton.elim j 0]
  have he : Sum.inr 0 ∈ commonLabels m 1 := ⟨0, rfl⟩
  refine ⟨(factor_card hl).ge.trans' (by omega), (factor_card hr).ge.trans' (by omega),
    .inr 0, ?_, fresh_not_loop L hl 0 hln, fresh_not_coloop (coindep_fresh L hl hlo) he,
    fresh_not_loop R hr 0 hrn, fresh_not_coloop (coindep_fresh R hr hro) he⟩
  simpa only [Matroid.mapEmbedding_ground_eq, hl.1, hr.1, image_univ] using (shared_labels X).trans hc

private theorem two_factors_of_interface {A : Matrix (Fin r) (Fin m) ℤ} {M : Matroid (Fin m)}
    {X : Finset (Fin m)} (hA : FullRowRankTU A) (hM : RepresentsAll A M)
    (hsep : TwoSeparation M X) (B : CutBlocks A M X)
    (U : Matrix (Fin B.topSize) (Fin 1) ℤ) (V : Matrix (Fin 1) ↥(Xᶜ) ℤ)
    (huv : B.C = U * V) (hv : V.submatrix id B.yBasis = 0) (i : Fin B.topSize) (hi : U i 0 = 1)
    (hl : Polyhedra.TotallyUnimodular (leftBlock B.D U (1 : Matrix (Fin 1) (Fin 1) ℤ)).matrix)
    (hr : Polyhedra.TotallyUnimodular (rightBlock V B.E (1 : Matrix (Fin 1) (Fin 1) ℤ)).matrix) :
    let L := leftBlock B.D U (1 : Matrix (Fin 1) (Fin 1) ℤ)
    let R := rightBlock V B.E (1 : Matrix (Fin 1) (Fin 1) ℤ)
    FullRowRankTU L.matrix ∧ FullRowRankTU R.matrix ∧
      LabelledSum 2 M L R ∧ KernelGluing A L R (fun a b ↦ a 0 + b 0 = 0) := by
  have hc : BinaryMatroids.connectivity M X = 1 := by have := hsep.1.2; omega
  let F : Matrix (Fin 1) (Fin 1) ℤ := 1
  let L := leftBlock B.D U F
  let R := rightBlock V B.E F
  have holdL := oldRank_leftBlock B U F
  have holdR := oldRank_rightBlock B U V F huv hv hc
  refine ⟨fullRank_of_oldRank L hl holdL, fullRank_of_oldRank R hr holdR, ?_, ?_⟩
  · apply labelledSum_of_binaryGluing L R hA hM hl hr (binaryGluing_blocks B U V F huv binary_surjective_one)
    intro ML MR hML hMR
    refine proper_singleton _ _ hML hMR ?_ holdL holdR ?_ ?_
    · have hs := hsep.1.1
      have h₁ := hs.2.1
      have h₂ := hs.2.2.1
      have he : M.E \ (X : Set _) = ↑(Xᶜ : Finset _) := by ext; simp [hM.1]
      rw [he] at h₂
      simpa only [Set.ncard_coe_finset] using And.intro h₁ h₂
    · intro hz
      have hh := congrFun hz i
      change ((U * F) i 0 : ℚ) = 0 at hh
      simp [F, hi] at hh
    · intro hz
      have hh := congrFun hz (finSumFinEquiv (.inl 0))
      change ((fromBlocks V F B.E 0 (finSumFinEquiv.symm (finSumFinEquiv (.inl 0))) (.inr 0) : ℤ) : ℚ) = 0 at hh
      simp [fromBlocks, F] at hh
  · apply kernelGluing_singleton A B.D U V B.E
    simpa [huv, ← mulVec_mulVec] using B.kernel

end Interfaces

section MixedCoordinates

open Set Submodule

/-- A rank-sized square minor gives integral coordinates for every column of a TU
matrix. The coordinate array is itself TU and contains the selected identity. -/
theorem mixed_coordinates {I J : Type} [Fintype I] [Fintype J] (C : Matrix I J ℤ)
    (hC : Polyhedra.TotallyUnimodular C) (hr : (C.map (Int.castRingHom ℚ)).rank = h) :
    ∃ (p : Fin h → I) (c : Fin h → J) (V : Matrix (Fin h) J ℤ),
      IsUnit (C.submatrix p c).det ∧ C = C.submatrix id c * V ∧
      Polyhedra.TotallyUnimodular V ∧ V.submatrix id c = 1 := by
  classical
  let f := Int.castRingHom ℚ
  let Q := C.map f
  obtain ⟨ι, g, hg, hsp, hlin⟩ := exists_linearIndependent' ℚ Q.col
  letI : Finite ι := Finite.of_injective g hg
  letI := Fintype.ofFinite ι
  have hcard : Fintype.card ι = h := by
    rw [← finrank_span_eq_card hlin, hsp, ← rank_eq_finrank_span_cols]
    exact hr
  let e : Fin h ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let c := g ∘ e
  let U := C.submatrix id c
  have hU : LinearIndependent ℚ (U.map f).col := hlin.comp e e.injective
  obtain ⟨p, hp⟩ := (BinaryMatroids.independent_iff_square (U.map f)).mp hU
  let H := C.submatrix p c
  let P := C.submatrix p id
  change (f.mapMatrix H).det ≠ 0 at hp
  rw [← RingHom.map_det] at hp
  have hh : IsUnit H.det := by
    obtain ⟨a, ha⟩ := (isTotallyUnimodular_iff_fintype C).mp hC (Fin h) p c
    change (a : ℤ) = H.det at ha
    rw [← ha] at hp ⊢
    cases a <;> simp at hp ⊢
  let V := H⁻¹ * P
  have hP : Polyhedra.TotallyUnimodular (H.fromCols P) := by
    have he : H.fromCols P = C.submatrix p (Sum.elim c id) := by ext i (j | j) <;> rfl
    exact he ▸ hC.submatrix _ _
  refine ⟨p, c, V, hh, ?_, Polyhedra.tu_basis_coordinates _ _ hP hh, H.nonsing_inv_mul hh⟩
  have hsp' : span ℚ (range (U.map f).col) = span ℚ (range Q.col) := by
    rw [← hsp]
    change span ℚ (range ((Q.col ∘ g) ∘ e)) = _
    rw [EquivLike.range_comp]
  have hHv : (V.map f) = H⁻¹.map f * P.map f := Matrix.map_mul
  apply Matrix.ext
  intro i j
  have hj : Q.col j ∈ LinearMap.range (U.map f).mulVecLin := by
    rw [range_mulVecLin, hsp']
    exact subset_span (mem_range_self j)
  obtain ⟨x, hx⟩ := hj
  have hxP : (H.map f) *ᵥ x = (P.map f).col j := funext fun k ↦ congrFun hx (p k)
  have hxV : (V.map f).col j = x := by
    have hVj : (V.map f).col j = (H⁻¹.map f) *ᵥ ((P.map f).col j) := by rw [hHv]; rfl
    rw [hVj, ← hxP, mulVec_mulVec]
    have hre : H⁻¹.map f * H.map f = 1 := by
      simpa using congrArg f.mapMatrix (H.nonsing_inv_mul hh)
    rw [hre, one_mulVec]
  have hq : (C.map f) i j = ((U * V).map f) i j := by
    rw [Matrix.map_mul]
    change Q.col j i = ((U.map f) *ᵥ ((V.map f).col j)) i
    rw [hxV]
    exact (congrFun hx i).symm
  change (C i j : ℚ) = ((U * V) i j : ℚ) at hq
  exact_mod_cast hq

end MixedCoordinates

section RankTwoMinors

open Set

/-- A square minor using two new columns changes by their two-dimensional
determinant. A minor using one new column is controlled by its individual
extension. A nonsingular minor cannot use three columns in the same plane. -/
theorem tu_rank_two_extension {I J T : Type} [Nonempty T] (D : Matrix I J ℤ)
    (U : Matrix I (Fin 2) ℤ) (H : Matrix (Fin 2) (Fin 2) ℤ)
    (G : Matrix (Fin 2) T ℤ) (hH : IsUnit H.det)
    (hpair : Polyhedra.TotallyUnimodular (D.fromCols (U * H)))
    (hminor : ∀ a : Fin 2 → T, |(G.submatrix id a).det| ≤ 1)
    (hsingle : ∀ t : T, Polyhedra.TotallyUnimodular
      (D.fromCols ((U * G).submatrix id (fun _ : Fin 1 ↦ t)))) :
    Polyhedra.TotallyUnimodular (D.fromCols (U * G)) := by
  classical
  intro n f g _ _
  let N := (D.fromCols (U * G)).submatrix f g
  change N.det ∈ _
  by_cases hn : N.det = 0
  · exact ⟨0, hn.symm⟩
  let P (i : Fin n) := (g i).isRight = true
  let S := {i : Fin n // P i}
  let O := {i : Fin n // ¬ P i}
  have hs (i : S) : ∃ a, g i.val = .inr a := Sum.isRight_iff.mp i.property
  have ho (i : O) : ∃ a, g i.val = .inl a := by
    have hi := i.property
    cases h : g i.val <;> simp_all [P]
  choose a ha using hs
  choose b hb using ho
  have hbound : Fintype.card S ≤ 2 := by
    let F := Int.castRingHom ℚ
    have hn' : (N.map F).det ≠ 0 := by
      change (F.mapMatrix N).det ≠ 0
      rw [← RingHom.map_det]
      change (N.det : ℚ) ≠ 0
      exact_mod_cast hn
    have hlin := linearIndependent_col_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn'))
    let L := ((U.submatrix f id).map F).mulVecLin
    have hcol : (N.map F).col ∘ (Subtype.val : S → Fin n) =
        L ∘ ((G.map F).col ∘ a) := by
      ext i j
      change F ((D.fromCols (U * G)) (f j) (g i.val)) = _
      rw [ha, fromCols_apply_inr]
      simp [L, Matrix.mulVec, dotProduct, Matrix.mul_apply, Function.comp_def, F, Matrix.col] <;> rfl
    have h' := hlin.comp (Subtype.val : S → Fin n) Subtype.val_injective
    rw [hcol] at h'
    have hh := (LinearIndependent.of_comp L h').fintype_card_le_finrank
    simpa using hh
  by_cases h₂ : Fintype.card S = 2
  · let u : Fin 2 ≃ S := (Fintype.equivFinOfCardEq h₂).symm
    let e : Fin 2 ⊕ O ≃ Fin n := (u.sumCongr (Equiv.refl O)).trans (Equiv.sumCompl P)
    let f' := f ∘ e
    let A := U.submatrix f' id
    let D' := D.submatrix f' b
    let W := G.submatrix id (a ∘ u)
    let K := H⁻¹ * W
    let N' := (A * H).fromCols D'
    have hbase : N' = (D.fromCols (U * H)).submatrix f'
        (Sum.elim Sum.inr (Sum.inl ∘ b)) := by ext x (j | j) <;> rfl
    have hne : N.submatrix e e = (A * W).fromCols D' := by
      ext i (j | j)
      · change D.fromCols (U * G) (f' i) (g (u j).val) = _
        rw [ha, fromCols_apply_inr]
        rfl
      · change D.fromCols (U * G) (f' i) (g j.val) = _
        rw [hb, fromCols_apply_inl]
        rfl
    have hmul : (A * W).fromCols D' =
        N' * fromBlocks K 0 0 (1 : Matrix O O ℤ) := by
      rw [show N' = (A * H).fromCols D' from rfl, fromCols_mul_fromBlocks]
      simp [K, Matrix.mul_assoc, H.mul_nonsing_inv_cancel_left W hH]
    have hnb := (isTotallyUnimodular_iff_fintype _).mp hpair (Fin 2 ⊕ O) f'
      (Sum.elim Sum.inr (Sum.inl ∘ b))
    rw [← hbase, Polyhedra.sign_iff_abs_le] at hnb
    have hk : |K.det| ≤ 1 := by
      rw [show K = H⁻¹ * W from rfl, det_mul, abs_mul]
      have hh := Int.isUnit_iff.mp (H.isUnit_nonsing_inv_det hH)
      rcases hh with hh | hh <;> simpa [hh, W] using hminor (a ∘ u)
    rw [Polyhedra.sign_iff_abs_le, ← det_submatrix_equiv_self e, hne, hmul, det_mul,
      det_fromBlocks_zero₂₁, det_one, mul_one, abs_mul]
    exact (mul_le_mul hnb hk (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hcard : Fintype.card S ≤ 1 := by omega
    letI : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hcard
    obtain ⟨t, ht⟩ : ∃ t : T, ∀ i, a i = t := by
      cases isEmpty_or_nonempty S with
      | inl h => exact ⟨Classical.choice ‹Nonempty T›, fun i ↦ isEmptyElim i⟩
      | inr h => exact ⟨a h.some, fun i ↦ congrArg a (Subsingleton.elim ..)⟩
    let pick : J ⊕ T → J ⊕ Fin 1 := Sum.map id (fun _ ↦ 0)
    have eqn : N = (D.fromCols ((U * G).submatrix id (fun _ : Fin 1 ↦ t))).submatrix f (pick ∘ g) := by
      ext i j
      cases h : g j with
      | inl k => simp [N, pick, h, fromCols]
      | inr k =>
        let l : S := ⟨j, by simp [P, h]⟩
        have he : k = t := (Sum.inr.inj (h.symm.trans (ha l))).trans (ht l)
        simp [N, pick, h, he, fromCols]
    rw [eqn]
    exact (isTotallyUnimodular_iff _).mp (hsingle t) _ _ _

end RankTwoMinors

section ThreeInterface

open Set

private theorem fresh_triangle_circuit {X : Finset (Fin m)} (L : Factor X 3)
    {ML : Matroid (↥X ⊕ Fin 3)} (hl : RepresentsAll L.matrix ML)
    (htu : Polyhedra.TotallyUnimodular L.matrix)
    (hk : ∀ t : Fin 3 → F₂, binaryMatrix L.matrix *ᵥ Sum.elim (fun _ ↦ 0) t = 0 ↔
      ∀ j, t j = t 0) : (ML.mapEmbedding (factorLabels X)).IsCircuit (commonLabels m 3) := by
  classical
  let M := ML.mapEmbedding (factorLabels X)
  have rep := (BinaryMatroids.tuReduction _ _ htu _).mp hl.2
  have cycles := embedded_cycles _ hl.1 rep (factorLabels X)
  let v : ↥X ⊕ Fin 3 → F₂ := Sum.elim 0 (fun _ ↦ 1)
  have all : labelledSupport X v = commonLabels m 3 := by
    ext (i | j) <;> simp [old_mem_support, fresh_mem_support, v, commonLabels]
  have hc : BinaryMatroids.IsCycle M (commonLabels m 3) :=
    (cycles _).mpr ⟨v, (hk _).mpr (fun _ ↦ rfl), all.symm⟩
  obtain ⟨parts, hparts, _, hunion⟩ := hc
  have hmem : Sum.inr (0 : Fin 3) ∈ ⋃ D ∈ parts, D := hunion ▸ (mem_range_self _ : Sum.inr 0 ∈ commonLabels m 3)
  obtain ⟨D, hd, h₀⟩ := mem_iUnion₂.mp hmem
  have hD := hparts D hd
  have hsub : D ⊆ commonLabels m 3 := hunion ▸ (fun _ hi ↦ mem_iUnion₂.mpr ⟨D, hd, hi⟩)
  have hcycle : BinaryMatroids.IsCycle M D := ⟨{D}, by simpa using hD, by simp, by simp⟩
  obtain ⟨w, hw, he⟩ := (cycles _).mp hcycle
  change D = labelledSupport X w at he
  have old (i : ↥X) : w (.inl i) = 0 := by
    by_contra h
    have hi : Sum.inl i.val ∈ D := he ▸ (old_mem_support w i.val).mpr ⟨_, h⟩
    obtain ⟨_, hx⟩ := hsub hi
    cases hx
  let t (j : Fin 3) := w (.inr j)
  have hsplit : w = Sum.elim (fun _ ↦ 0) t := funext (fun i ↦ by cases i with
    | inl i => exact old i
    | inr _ => rfl)
  have hconst := (hk t).mp (hsplit ▸ hw)
  have hn : t 0 ≠ 0 := (fresh_mem_support w 0).mp (he ▸ h₀)
  have hall : commonLabels m 3 ⊆ D := by
    rintro _ ⟨j, rfl⟩
    rw [he, fresh_mem_support]
    exact (show t j ≠ 0 by rwa [hconst j])
  exact hsub.antisymm hall ▸ hD

private theorem binary_triangle_kernel (t : Fin 3 → F₂) :
    binaryMatrix triangleMatrix *ᵥ t = 0 ↔ ∀ j, t j = t 0 := by
  have h : binaryMatrix triangleMatrix *ᵥ t = ![t 0 - t 2, t 1 - t 2] := by
    ext i
    fin_cases i <;> simp [binaryMatrix, triangleMatrix, mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
  rw [h]
  constructor
  · intro he
    have h₀ : t 0 - t 2 = 0 := congrFun he 0
    have h₁ : t 1 - t 2 = 0 := congrFun he 1
    intro j
    fin_cases j <;> simp [sub_eq_zero.mp h₀, sub_eq_zero.mp h₁]
  · intro ht
    ext i
    fin_cases i <;> simp [ht 1, ht 2]

private theorem binary_triangle_left {X : Finset (Fin m)} (D : Matrix (Fin p) ↥X ℤ)
    (U : Matrix (Fin p) (Fin 2) ℤ) (hu : Function.Injective (binaryMatrix U).mulVec)
    (t : Fin 3 → F₂) : binaryMatrix (leftBlock D U triangleMatrix).matrix *ᵥ
      Sum.elim (fun _ ↦ 0) t = 0 ↔ ∀ j, t j = t 0 := by
  let f := Int.castRingHom F₂
  have he : binaryMatrix (leftBlock D U triangleMatrix).matrix =
      (D.map f).fromCols ((U * triangleMatrix).map f) := by ext i (j | j) <;> rfl
  change (binaryMatrix (leftBlock D U triangleMatrix).matrix : Matrix (Fin p) _ _) *ᵥ
    Sum.elim 0 t = 0 ↔ _
  calc
    _ ↔ (U.map f) *ᵥ (binaryMatrix triangleMatrix *ᵥ t) = 0 := by
      apply iff_of_eq
      apply congrArg (· = 0)
      exact (congrArg (fun Z : Matrix (Fin p) (↥X ⊕ Fin 3) F₂ ↦ Z *ᵥ Sum.elim 0 t) he).trans
        (by rw [fromCols_mulVec_sumElim, mulVec_zero, zero_add, Matrix.map_mul, ← mulVec_mulVec])
    _ ↔ binaryMatrix triangleMatrix *ᵥ t = 0 := by
      simpa only [mulVec_zero] using hu.eq_iff (a := binaryMatrix triangleMatrix *ᵥ t) (b := 0)
    _ ↔ _ := binary_triangle_kernel t

private theorem binary_triangle_right {Y : Finset (Fin m)} (V : Matrix (Fin 2) ↥Y ℤ)
    (E : Matrix (Fin q) ↥Y ℤ) (t : Fin 3 → F₂) :
    binaryMatrix (rightBlock V E triangleMatrix).matrix *ᵥ Sum.elim (fun _ ↦ 0) t = 0 ↔
      ∀ j, t j = t 0 := by
  rw [← binary_triangle_kernel]
  let N := binaryMatrix (rightBlock V E triangleMatrix).matrix
  have ht (i : Fin 2 ⊕ Fin q) : (N *ᵥ Sum.elim (fun _ ↦ 0) t) (finSumFinEquiv i) =
      Sum.elim (binaryMatrix triangleMatrix *ᵥ t) 0 i := by
    cases i <;> simp [N, rightBlock, binaryMatrix, mulVec, dotProduct, fromBlocks]
  constructor
  · intro h
    exact funext (fun i ↦ (ht (.inl i)).symm.trans (congrFun h _))
  · intro h
    ext i
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    cases a with
    | inl j => exact (ht (.inl j)).trans (congrFun h j)
    | inr j => exact ht (.inr j)

private theorem injective_from_unit_minor {I : Type} {K : Type} [CommRing K]
    (U : Matrix I (Fin h) K) (p : Fin h → I) (hu : IsUnit (U.submatrix p id).det) :
    Function.Injective U.mulVec := by
  intro x y hxy
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det (U.submatrix p id)).mpr hu)
  exact funext fun i ↦ congrFun hxy (p i)

/-- Once the signed TU extension along the shared plane is available, all gluing,
rank, positivity and proper-interface clauses of the three-cut follow. -/
theorem three_factors_of_interface {A : Matrix (Fin r) (Fin m) ℤ} {M : Matroid (Fin m)}
    {X : Finset (Fin m)} (hA : FullRowRankTU A) (hM : RepresentsAll A M)
    (B : CutBlocks A M X) (hc : BinaryMatroids.connectivity M X = 2) (size : 4 ≤ X.card ∧ 4 ≤ Xᶜ.card)
    (U : Matrix (Fin B.topSize) (Fin 2) ℤ) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ)
    (p : Fin 2 → Fin B.topSize) (hu : IsUnit (U.submatrix p id).det) (huv : B.C = U * V)
    (hl : Polyhedra.TotallyUnimodular (leftBlock B.D U triangleMatrix).matrix)
    (hr : Polyhedra.TotallyUnimodular (rightBlock V B.E triangleMatrix).matrix) :
    let L := leftBlock B.D U triangleMatrix
    let R := rightBlock V B.E triangleMatrix
    FullRowRankTU L.matrix ∧ FullRowRankTU R.matrix ∧
      LabelledSum 3 M L R ∧ PositiveTriangle L ∧ PositiveTriangle R ∧
      KernelGluing A L R (fun a b ↦ tracePartial a + tracePartial b = 0) := by
  let L := leftBlock B.D U triangleMatrix
  let R := rightBlock V B.E triangleMatrix
  have hu' := injective_from_unit_minor U p hu
  have hu₂ : Function.Injective (binaryMatrix U).mulVec := by
    apply injective_from_unit_minor _ p
    change IsUnit (((Int.castRingHom F₂).mapMatrix (U.submatrix p id)).det)
    rw [← RingHom.map_det]
    exact hu.map _
  have hv : V.submatrix id B.yBasis = 0 := by
    ext i j
    have hx : U *ᵥ (V.col (B.yBasis j)) = 0 := by
      ext k
      change (U * V) k (B.yBasis j) = 0
      rw [← huv]
      exact congrFun (congrFun B.c_zero k) j
    exact congrFun (hu' (hx.trans U.mulVec_zero.symm)) i
  have holdL := oldRank_leftBlock B U triangleMatrix
  have holdR := oldRank_rightBlock B U V triangleMatrix huv hv hc
  refine ⟨fullRank_of_oldRank L hl holdL, fullRank_of_oldRank R hr holdR, ?_,
    positiveTriangle_leftBlock B.D U hu', positiveTriangle_rightBlock V B.E, ?_⟩
  · apply labelledSum_of_binaryGluing L R hA hM hl hr
      (binaryGluing_blocks B U V _ huv binary_surjective_triangle)
    intro ML MR hML hMR
    have hcommon : (ML.mapEmbedding (factorLabels X)).E ∩ (MR.mapEmbedding (factorLabels Xᶜ)).E =
        commonLabels m 3 := by simpa [hML.1, hMR.1] using shared_labels (s := 3) X
    change 7 ≤ _ ∧ 7 ≤ _ ∧ _ ∧ _ ∧ _ ∧ _
    rw [hcommon, factor_card hML, factor_card hMR]
    refine ⟨by omega, by omega, ?_, fresh_triangle_circuit _ hML hl (binary_triangle_left B.D U hu₂),
      fresh_triangle_circuit _ hMR hr (binary_triangle_right V B.E), ?_⟩
    · simp [commonLabels, ncard_range_of_injective Sum.inr_injective]
    · intro T hT
      exact ⟨fun h ↦ h.not_indep ((coindep_fresh L hML holdL).subset hT),
        fun h ↦ h.not_indep ((coindep_fresh R hMR holdR).subset hT)⟩
  · apply kernelGluing_triangle A B.D U V B.E
    simpa [huv, ← mulVec_mulVec] using B.kernel

end ThreeInterface

section TriangularFactors

private theorem append_unit_columns {I J T : Type} [DecidableEq I] {D : Matrix I J ℤ}
    (hd : Polyhedra.TotallyUnimodular D) (W : Matrix I T ℤ)
    (hw : Nonempty I → ∀ t, ∃ i : I, ∃ s : SignType, W.col t = Pi.single i s.cast) :
    Polyhedra.TotallyUnimodular (D.fromCols W) := by
  apply (transpose_isTotallyUnimodular_iff _).mp
  rw [transpose_fromCols]
  exact hd.transpose.fromRows_unitlike hw

/-- For a minor meeting both rows, the row subtraction is internal to the
minor. If it omits the subtrahend row, the original restricted matrix suffices. -/
private theorem tu_of_subtracted_row {I J : Type} [DecidableEq I] (A : Matrix I J ℤ)
    (i j : I) (hne : i ≠ j)
    (hd : Polyhedra.TotallyUnimodular (A.submatrix (Subtype.val : {a // a ≠ j} → I) id))
    (ht : Polyhedra.TotallyUnimodular (A.updateRow i (A i - A j))) : Polyhedra.TotallyUnimodular A := by
  classical
  intro n f g hf hg
  by_cases hj : ∃ b, f b = j
  · obtain ⟨b, hb⟩ := hj
    let N := A.submatrix f g
    let T := A.updateRow i (A i - A j)
    have hminor := (isTotallyUnimodular_iff _).mp ht n f g
    by_cases hi : ∃ a, f a = i
    · obtain ⟨a, ha⟩ := hi
      have hne' : a ≠ b := fun h ↦ hne (ha.symm.trans ((congrArg f h).trans hb))
      have heq : T.submatrix f g = N.updateRow a (N a + (-1 : ℤ) • N b) := by
        ext k l
        by_cases hk : k = a
        · subst k
          simp [T, N, ha, hb, Matrix.updateRow_self, sub_eq_add_neg]
        · have hfk : f k ≠ i := fun e ↦ hk (hf (e.trans ha.symm))
          simp [T, N, Matrix.updateRow_ne, hk, hfk]
      change (T.submatrix f g).det ∈ _ at hminor
      rwa [heq, det_updateRow_add_smul_self N hne'] at hminor
    · have heq : T.submatrix f g = N := by
        ext k l
        exact congrFun (Matrix.updateRow_ne (M := A) (i' := f k) (by exact fun hk ↦ hi ⟨k,hk⟩)) (g l)
      change (T.submatrix f g).det ∈ _ at hminor
      rw [heq] at hminor
      exact hminor
  · let f' (a : Fin n) : {a // a ≠ j} := ⟨f a, fun ha ↦ hj ⟨a,ha⟩⟩
    exact (isTotallyUnimodular_iff _).mp hd n f' g

/-- Appending a shared column with two negative entries is controlled by the
old matrix and its row-difference tableau. -/
private theorem tu_append_pair {I J : Type} [DecidableEq I] (D : Matrix I J ℤ)
    (a b : I) (hne : a ≠ b) (hd : Polyhedra.TotallyUnimodular D)
    (ht : Polyhedra.TotallyUnimodular (D.updateRow b (D b - D a))) :
    Polyhedra.TotallyUnimodular (D.fromCols (fun i (_ : Fin 1) ↦ if i = a ∨ i = b then -1 else 0)) := by
  let A := D.fromCols (fun i (_ : Fin 1) ↦ if i = a ∨ i = b then -1 else 0)
  let unitCol (j : I) : Matrix I (Fin 1) ℤ := fun i _ ↦ (Pi.single j (-1) : I → ℤ) i
  have hu {N : Matrix I J ℤ} (hN : Polyhedra.TotallyUnimodular N) (j : I) :
      Polyhedra.TotallyUnimodular (N.fromCols (unitCol j)) :=
    append_unit_columns hN _ (fun _ _ ↦ ⟨j, -1, rfl⟩)
  apply tu_of_subtracted_row A b a hne.symm
  · have he : A.submatrix (Subtype.val : {i // i ≠ a} → I) id =
        (D.fromCols (unitCol b)).submatrix (Subtype.val : {i // i ≠ a} → I) id := by
      ext i (j | j)
      · rfl
      · simp [A, unitCol, fromCols, Ne.symm i.property, Pi.single_apply, eq_comm]
    rw [he]
    exact (hu hd b).submatrix _ _
  · have he : A.updateRow b (A b - A a) = (D.updateRow b (D b - D a)).fromCols (unitCol a) := by
      ext i (j | j)
      · by_cases h : i = b <;> simp [A, fromCols, Matrix.updateRow, Function.update, h]
      · by_cases h : i = b <;> by_cases h' : i = a <;>
          simp_all [A, fromCols, unitCol, Matrix.updateRow, Function.update, Pi.single_apply, eq_comm]
    rw [he]
    exact hu ht a

/-- The rows needed above the unchanged bottom block on the right. -/
def rowDirections : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, -1; 0, 1, 1]

private theorem triangle_minors (a : Fin 2 → Fin 3) :
    |(triangleMatrix.submatrix id a).det| ≤ 1 :=
  (by decide : ∀ a : Fin 2 → Fin 3, |(triangleMatrix.submatrix id a).det| ≤ 1) a

private theorem rowDirections_minors (a : Fin 2 → Fin 3) :
    |(rowDirections.submatrix id a).det| ≤ 1 :=
  (by decide : ∀ a : Fin 2 → Fin 3, |(rowDirections.submatrix id a).det| ≤ 1) a

theorem leftBlock_tu_of_third {X : Finset (Fin m)} (D : Matrix (Fin p) ↥X ℤ)
    (U : Matrix (Fin p) (Fin 2) ℤ) (hpair : Polyhedra.TotallyUnimodular (D.fromCols U))
    (hthird : Polyhedra.TotallyUnimodular
      (D.fromCols ((U * triangleMatrix).submatrix id (fun _ : Fin 1 ↦ 2)))) :
    Polyhedra.TotallyUnimodular (leftBlock D U triangleMatrix).matrix := by
  apply tu_rank_two_extension D U 1 triangleMatrix (by simp) (by simpa using hpair) triangle_minors
  intro t
  have hcol (j : Fin 2) : Polyhedra.TotallyUnimodular
      (D.fromCols (U.submatrix id (fun _ : Fin 1 ↦ j))) := by
    have he : D.fromCols (U.submatrix id (fun _ : Fin 1 ↦ j)) =
        (D.fromCols U).submatrix id (Sum.map id (fun _ : Fin 1 ↦ j)) := by ext i (k | k) <;> rfl
    rw [he]
    exact hpair.submatrix _ _
  fin_cases t
  · convert hcol 0 using 2
    ext i (j | j) <;> simp [fromCols, triangleMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · convert hcol 1 using 2
    ext i (j | j) <;> simp [fromCols, triangleMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · exact hthird

theorem rightBlock_tu_of_rows {A : Matrix (Fin r) (Fin m) ℤ} {M : Matroid (Fin m)}
    {X : Finset (Fin m)} (B : CutBlocks A M X) (U : Matrix (Fin B.topSize) (Fin 2) ℤ)
    (V : Matrix (Fin 2) ↥(Xᶜ) ℤ) (p : Fin 2 → Fin B.topSize)
    (hu : IsUnit (U.submatrix p id).det) (huv : B.C = U * V)
    (hrows : ∀ t : Fin 3, Polyhedra.TotallyUnimodular
      (B.E.transpose.fromCols ((V.transpose * rowDirections).submatrix id (fun _ : Fin 1 ↦ t)))) :
    Polyhedra.TotallyUnimodular (rightBlock V B.E triangleMatrix).matrix := by
  let Z := B.E.transpose.fromCols (V.transpose * rowDirections)
  have hz : Z.IsTotallyUnimodular := by
    apply tu_rank_two_extension B.E.transpose V.transpose (U.submatrix p id).transpose
      rowDirections (by rw [det_transpose]; exact hu) _ rowDirections_minors hrows
    let f : Fin B.bottomSize ⊕ Fin 2 → Fin B.topSize ⊕ Fin B.bottomSize :=
      Sum.elim Sum.inr (Sum.inl ∘ p)
    have he : B.E.transpose.fromCols (V.transpose * (U.submatrix p id).transpose) =
        (fromBlocks B.D B.C 0 B.E).transpose.submatrix Sum.inr f := by
      ext i (j | j)
      · rfl
      · change (V.transpose * (U.submatrix p id).transpose) i j = B.C (p j) i
        rw [huv, ← transpose_mul]
        rfl
    exact he ▸ B.tu.transpose.submatrix _ _
  let W := V.fromRows B.E
  let row (t : Fin 2 → Fin 3) : Fin 2 ⊕ Fin B.bottomSize → Fin B.bottomSize ⊕ Fin 3 :=
    Sum.elim (Sum.inr ∘ t) Sum.inl
  have hW : W.IsTotallyUnimodular := by
    have he : W = Z.transpose.submatrix (row ![0,1]) id := by
      ext (a | b) j
      · fin_cases a <;> simp [W, Z, row, fromRows, fromCols, Function.swap, Matrix.mul_apply, rowDirections, Fin.sum_univ_two] <;> rfl
      · rfl
    exact he ▸ hz.transpose.submatrix _ _
  have hW' : (W.updateRow (.inl 1) (W (.inl 1) - W (.inl 0))).IsTotallyUnimodular := by
    have he : W.updateRow (.inl 1) (W (.inl 1) - W (.inl 0)) = Z.transpose.submatrix (row ![0,2]) id := by
      ext (a | b) j
      · fin_cases a <;> simp [W, Z, row, fromRows, fromCols, Function.swap, Matrix.updateRow, Function.update,
          rowDirections, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm] <;> rfl
      · simp [W, Z, row, Matrix.updateRow, Function.update, fromRows, fromCols, Function.swap] <;> rfl
    exact he ▸ hz.transpose.submatrix _ _
  let a : Fin 2 ⊕ Fin B.bottomSize := .inl 0
  let b : Fin 2 ⊕ Fin B.bottomSize := .inl 1
  let N := W.fromCols (fun i (_ : Fin 1) ↦ if i = a ∨ i = b then -1 else 0)
  have hn : N.IsTotallyUnimodular := tu_append_pair W a b (by simp [a,b]) hW hW'
  let E : Matrix (Fin 2 ⊕ Fin B.bottomSize) (Fin 2) ℤ := fun i j ↦ (Pi.single (.inl j) 1 : Fin 2 ⊕ Fin B.bottomSize → ℤ) i
  have hne := append_unit_columns hn E (fun _ t ↦ ⟨.inl t, 1, rfl⟩)
  let g : ↥(Xᶜ) ⊕ Fin 3 → (↥(Xᶜ) ⊕ Fin 1) ⊕ Fin 2 :=
    Sum.elim (Sum.inl ∘ Sum.inl) ![.inr 0, .inr 1, .inl (.inr 0)]
  have he : fromBlocks V triangleMatrix B.E 0 = (N.fromCols E).submatrix id g := by
    ext (i | i) (j | t)
    · rfl
    · fin_cases i <;> fin_cases t <;> simp [N, E, a, b, g, triangleMatrix, fromCols, fromBlocks, Pi.single_apply]
    · rfl
    · fin_cases t <;> simp [N, E, a, b, g, fromCols, fromBlocks, Pi.single_apply]
  change Polyhedra.TotallyUnimodular ((fromBlocks V triangleMatrix B.E 0).submatrix finSumFinEquiv.symm id)
  rw [he]
  exact (hne.submatrix _ _).submatrix _ _

end TriangularFactors

section SupportPaths

/-- A shortest path in the column support graph selects a bidiagonal
rectangular submatrix. The endpoint columns may carry interface coordinates. -/
structure PathMinor {I J : Type} (E : Matrix I J ℤ) where
  length : ℕ
  positive : 0 < length
  row : Fin length → I
  col : Fin (length + 1) → J
  leftUnit : ∀ i, IsUnit (E (row i) (col i.castSucc))
  rightUnit : ∀ i, IsUnit (E (row i) (col i.succ))
  off : ∀ i j, j ≠ i.castSucc → j ≠ i.succ → E (row i) (col j) = 0

private theorem sum_two_support {K : Type} [Fintype K] {a b : K} (hab : a ≠ b)
    (f : K → ℤ) (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k, f k = f a + f b := by
  classical
  have he := Finset.sum_subset (Finset.subset_univ ({a,b} : Finset K))
    (f := f) (fun k _ hk ↦ hf k (fun h ↦ hk (by simp [h])) (fun h ↦ hk (by simp [h])))
  simpa [hab] using he.symm

/-- The unit kernel vector normalized at the last column is shared by every
upper tableau projected along this path. -/
private theorem PathMinor.kernelUnits {I J : Type} {E : Matrix I J ℤ} (P : PathMinor E) :
    ∃ z : Fin (P.length + 1) → ℤˣ, z (Fin.last _) = 1 ∧
      (E.submatrix P.row P.col) *ᵥ (fun j ↦ (z j : ℤ)) = 0 := by
  classical
  let a (i : Fin P.length) := (P.leftUnit i).unit
  let b (i : Fin P.length) := (P.rightUnit i).unit
  let t : Fin (P.length + 1) → ℤˣ := Fin.induction 1 (fun i v ↦ -(a i) * (b i)⁻¹ * v)
  let z (i : Fin (P.length + 1)) := t i / t (Fin.last _)
  refine ⟨z, by simp [z], ?_⟩
  ext i
  change ∑ j, E (P.row i) (P.col j) * (z j : ℤ) = 0
  rw [sum_two_support (a := i.castSucc) (b := i.succ) (by exact ne_of_lt Fin.castSucc_lt_succ) _
    (fun j h₁ h₂ ↦ by rw [P.off i j h₁ h₂, zero_mul])]
  have hz : z i.succ = -(a i) * (b i)⁻¹ * z i.castSucc := by
    simp [z, t, div_eq_mul_inv, mul_assoc]
  have ha : (a i : ℤ) = E (P.row i) (P.col i.castSucc) := (P.leftUnit i).unit_spec
  have hb : (b i : ℤ) = E (P.row i) (P.col i.succ) := (P.rightUnit i).unit_spec
  rw [← ha, ← hb, hz]
  rcases Int.isUnit_iff.mp (b i).isUnit with hb | hb <;> simp [hb]

/-- Eliminating the selected private rows carries a signed sum of the two
endpoint columns to the protected block. Its sign depends only on the path
entries, so the same sign works in simultaneous tableaux. -/
private theorem PathMinor.contractWith {I J : Type} {E : Matrix I J ℤ} (P : PathMinor E)
    (z : Fin (P.length + 1) → ℤˣ) (hend : z (Fin.last _) = 1)
    (hz : (E.submatrix P.row P.col) *ᵥ (fun j ↦ (z j : ℤ)) = 0) :
    ∀ {K L : Type} (D : Matrix K L ℤ) (W : Matrix K J ℤ),
      Polyhedra.TotallyUnimodular (fromBlocks D W 0 E) →
      (∀ j : Fin (P.length + 1), j ≠ 0 → j ≠ Fin.last _ → W.col (P.col j) = 0) →
      Polyhedra.TotallyUnimodular (D.fromCols (fun i (_ : Fin 1) ↦
        (z 0 : ℤ) * W i (P.col 0) + W i (P.col (Fin.last _)))) := by
  classical
  intro K L D W hmat hzero
  let H := E.submatrix P.row (P.col ∘ Fin.castSucc)
  let last := P.col (Fin.last _)
  let k : Fin P.length → ℤ := fun j ↦ (z j.castSucc : ℤ)
  let v (i : Fin P.length) := E (P.row i) last
  have htri : H.IsUpperTriangular := by
    intro i j hj
    change j.val < i.val at hj
    apply P.off
    · exact fun he ↦ (Nat.ne_of_lt hj) (congrArg (Fin.val (n := P.length+1)) he)
    · intro he
      have hv : j.val = i.val + 1 := congrArg Fin.val he
      omega
  have hH : IsUnit H.det := by
    rw [det_of_isUpperTriangular htri]
    exact IsUnit.prod_iff.mpr fun i _ ↦ P.leftUnit i
  have hHv : H *ᵥ k = -v := by
    ext i
    have hi := congrFun hz i
    change (∑ j, E (P.row i) (P.col j) * (z j : ℤ)) = 0 at hi
    rw [Fin.sum_univ_castSucc, hend] at hi
    change (∑ j : Fin P.length, E (P.row i) (P.col j.castSucc) * (z j.castSucc : ℤ)) = -E (P.row i) last
    simpa [last, eq_neg_iff_add_eq_zero] using hi
  have hInv : H⁻¹ *ᵥ v = -k := by
    calc H⁻¹ *ᵥ v = H⁻¹ *ᵥ -(H *ᵥ k) := by rw [hHv, neg_neg]
         _ = -k := by rw [mulVec_neg, mulVec_mulVec, nonsing_inv_mul H hH, one_mulVec]
  let B : Matrix (Fin P.length) (L ⊕ Fin 1) ℤ := fun i ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ v i)
  let C := W.submatrix id (P.col ∘ Fin.castSucc)
  let Q := D.fromCols (fun i (_ : Fin 1) ↦ W i last)
  have hsub : fromBlocks H B C Q = (fromBlocks D W 0 E).submatrix
      (Sum.elim (Sum.inr ∘ P.row) Sum.inl)
      (Sum.elim (Sum.inr ∘ P.col ∘ Fin.castSucc) (Sum.elim Sum.inl (fun _ : Fin 1 ↦ Sum.inr last))) := by
    ext (i | i) (j | (j | j)) <;> rfl
  have hsch := Polyhedra.tu_schur H B C Q (hsub ▸ hmat.submatrix _ _) hH
  convert hsch using 1
  ext i (j | j)
  · change D i j = D i j - ((C * H⁻¹) *ᵥ (0 : Fin P.length → ℤ)) i
    simp
  · have hc : ((C * H⁻¹) * B) i (.inr j) = -(C *ᵥ k) i := by
      change ((C * H⁻¹) *ᵥ v) i = _
      rw [← mulVec_mulVec, hInv, mulVec_neg]
      rfl
    change _ = W i last - ((C * H⁻¹) * B) i (.inr j)
    rw [hc, sub_neg_eq_add]
    have hne : (0 : Fin (P.length + 1)) ≠ Fin.last _ := by
      intro he
      have := congrArg Fin.val he
      simpa [Nat.ne_of_gt P.positive] using this.symm
    have hsum := sum_two_support hne (fun j ↦ W i (P.col j) * (z j : ℤ))
      (fun j h₁ h₂ ↦ by have he := congrFun (hzero j h₁ h₂) i; change W i (P.col j) = 0 at he; simp [he])
    rw [Fin.sum_univ_castSucc, hend] at hsum
    change _ = W i last + ∑ j : Fin P.length, W i (P.col j.castSucc) * (z j.castSucc : ℤ)
    simp only [Units.val_one, mul_one] at hsum
    change (z 0 : ℤ) * W i (P.col 0) + W i last = _
    rw [mul_comm (z 0 : ℤ), add_comm (W i last)]
    exact hsum.symm

theorem PathMinor.contract {I J : Type} {E : Matrix I J ℤ} (P : PathMinor E) :
    ∃ u : ℤˣ, ∀ {K L : Type} (D : Matrix K L ℤ) (W : Matrix K J ℤ),
      Polyhedra.TotallyUnimodular (fromBlocks D W 0 E) →
      (∀ j : Fin (P.length + 1), j ≠ 0 → j ≠ Fin.last _ → W.col (P.col j) = 0) →
      Polyhedra.TotallyUnimodular (D.fromCols (fun i (_ : Fin 1) ↦
        (u : ℤ) * W i (P.col 0) + W i (P.col (Fin.last _)))) := by
  classical
  obtain ⟨z, hend, hz⟩ := P.kernelUnits
  exact ⟨z 0,P.contractWith z hend hz⟩

/-- Column adjacency records a common nonzero private row. -/
def columnGraph {I J : Type} (E : Matrix I J ℤ) : SimpleGraph J where
  Adj a b := a ≠ b ∧ ∃ i, E i a ≠ 0 ∧ E i b ≠ 0
  symm := ⟨fun _ _ ⟨hne,i,ha,hb⟩ ↦ ⟨hne.symm,i,hb,ha⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Two groups of columns with disjoint private row supports. -/
structure SupportSplit {I J : Type} (E : Matrix I J ℤ) (red blue : Set J) where
  rows : Set I
  cols : Set J
  red_subset : red ⊆ cols
  blue_outside : blue ⊆ colsᶜ
  incidence : ∀ i j, E i j ≠ 0 → (i ∈ rows ↔ j ∈ cols)

private theorem tu_entry_unit {I J : Type} {E : Matrix I J ℤ} (hE : E.IsTotallyUnimodular)
    {i : I} {j : J} (h : E i j ≠ 0) : IsUnit (E i j) := by
  obtain ⟨s,hs⟩ := hE.apply i j
  cases s <;> simp_all [← hs]

theorem path_or_split {I J : Type} (E : Matrix I J ℤ) (hE : E.IsTotallyUnimodular)
    (red blue : Set J) (hdis : Disjoint red blue) :
    (∃ P : PathMinor E, P.col 0 ∈ red ∧ P.col (Fin.last _) ∈ blue ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last _ → P.col j ∉ red ∧ P.col j ∉ blue) ∨
    Nonempty (SupportSplit E red blue) := by
  classical
  let G := columnGraph E
  let Q (n : ℕ) := ∃ a ∈ red, ∃ b ∈ blue, ∃ w : G.Walk a b, w.length = n
  by_cases hpath : ∃ n, Q n
  · left
    obtain ⟨a,ha,b,hb,w,hw⟩ := Nat.find_spec hpath
    have hmin {a' b' : J} (ha' : a' ∈ red) (hb' : b' ∈ blue) (v : G.Walk a' b') :
        w.length ≤ v.length := hw ▸ Nat.find_min' hpath ⟨a',ha',b',hb',v,rfl⟩
    have hpos : 0 < w.length := by
      by_contra! h
      have e : a = b := by simpa [Nat.eq_zero_of_le_zero h] using w.getVert_length
      exact Set.disjoint_left.mp hdis ha (e ▸ hb)
    let c (j : Fin (w.length+1)) := w.getVert j
    have adj (i : Fin w.length) : G.Adj (c i.castSucc) (c i.succ) := w.adj_getVert_succ i.isLt
    choose d hd hd' using fun i ↦ (adj i).2
    have near {i j : Fin (w.length+1)} (d' : I) (hi : E d' (c i) ≠ 0) (hj : E d' (c j) ≠ 0) :
        j.val ≤ i.val + 1 := by
      have hedge : ∃ t : G.Walk (c i) (c j), t.length ≤ 1 := by
        by_cases he : c i = c j
        · exact ⟨.copy (.nil : G.Walk (c i) (c i)) rfl he, by simp⟩
        · have he' : G.Adj (c i) (c j) := ⟨he,d',hi,hj⟩
          exact ⟨he'.toWalk, by simp⟩
      obtain ⟨t,ht⟩ := hedge
      have h := hmin ha hb (((w.take i).append t).append (w.drop j))
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at h
      have := j.isLt
      omega
    let P : PathMinor E := {
      length := w.length
      positive := hpos
      row := d
      col := c
      leftUnit := fun i ↦ tu_entry_unit hE (hd i)
      rightUnit := fun i ↦ tu_entry_unit hE (hd' i)
      off := by
        intro i j h₁ h₂
        by_contra he
        have hL := near (d i) he (hd' i)
        have hR := near (d i) (hd i) he
        change i.val+1 ≤ j.val+1 at hL
        change j.val ≤ i.val+1 at hR
        exact Or.elim (show j.val = i.val ∨ j.val = i.val + 1 by omega)
          (fun h ↦ h₁ (Fin.ext h)) (fun h ↦ h₂ (Fin.ext h)) }
    refine ⟨P, by simpa [P,c] using ha, by simpa [P,c] using hb, ?_⟩
    intro j h₀ hend
    have h₀' : j.val ≠ 0 := fun h ↦ h₀ (Fin.ext h)
    have hend' : j.val ≠ w.length := fun h ↦ hend (Fin.ext h)
    have hj : j.val ≤ w.length := Nat.le_of_lt_succ j.isLt
    constructor
    · intro hred
      have h := hmin hred hb (w.drop j)
      rw [SimpleGraph.Walk.drop_length] at h
      omega
    · intro hblue
      have h := hmin ha hblue (w.take j)
      rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr hj] at h
      exact hend' (le_antisymm hj h)
  · right
    let T : Set J := {j | ∃ a ∈ red, G.Reachable a j}
    let R : Set I := {i | ∃ j ∈ T, E i j ≠ 0}
    refine ⟨⟨R, T, fun j hj ↦ ⟨j,hj,.refl _⟩, ?_, ?_⟩⟩
    · rintro b hb ⟨a,ha,⟨w⟩⟩
      exact hpath ⟨w.length,a,ha,b,hb,w,rfl⟩
    · intro i j h
      refine ⟨?_, fun hj ↦ ⟨j,hj,h⟩⟩
      rintro ⟨k,⟨a,ha,hr⟩,hk⟩
      rcases eq_or_ne k j with rfl | hne
      · exact ⟨a,ha,hr⟩
      · have hadj : G.Adj k j := ⟨hne,i,hk,h⟩
        exact ⟨a,ha,hr.trans hadj.reachable⟩

end SupportPaths

section ReducedCuts

open Set

private theorem rank_le_ncard (M : Matroid (Fin m)) (Z : Set (Fin m)) :
    BinaryMatroids.rank M Z ≤ Z.ncard := by
  rw [← Nat.cast_le (α := ℕ∞), BinaryMatroids.cast_rank, Z.toFinite.cast_ncard_eq]
  exact M.eRk_le_encard Z

private theorem rank_increment {M : Matroid (Fin m)} {Z W : Set (Fin m)} (h : Z ⊆ W)
    (T : Set (Fin m)) : BinaryMatroids.rank M Z + BinaryMatroids.rank M (W ∪ T) ≤ BinaryMatroids.rank M W + BinaryMatroids.rank M (Z ∪ T) := by
  have hs := BinaryMatroids.rank_submod M W (Z ∪ T)
  rw [← union_assoc, union_eq_self_of_subset_right h] at hs
  have hm := BinaryMatroids.rank_mono M (subset_inter h (subset_union_left : Z ⊆ Z ∪ T))
  omega

/-- Rank additivity on a partition prevents every circuit contained in the
union from meeting both shores. -/
private theorem circuit_on_one_side {M : Matroid (Fin m)} {P Q T : Set (Fin m)}
    (hd : Disjoint P Q) (hadd : BinaryMatroids.rank M (P ∪ Q) = BinaryMatroids.rank M P + BinaryMatroids.rank M Q)
    (hT : M.IsCircuit T) (hsub : T ⊆ P ∪ Q) : T ⊆ P ∨ T ⊆ Q := by
  by_contra! h
  let U := T ∩ P
  let V := T ∩ Q
  have hu : U ∪ V = T := by simp [U, V, ← inter_union_distrib_left, inter_eq_left.mpr hsub]
  have hI : M.Indep U := hT.ssubset_indep (inter_subset_left.ssubset_of_ne
    (fun he ↦ h.1 (he ▸ (inter_subset_right : U ⊆ P))))
  have hJ : M.Indep V := hT.ssubset_indep (inter_subset_left.ssubset_of_ne
    (fun he ↦ h.2 (he ▸ (inter_subset_right : V ⊆ Q))))
  have h₁ := rank_increment (M := M) (inter_subset_right : U ⊆ P) V
  have h₂ := rank_increment (M := M) (inter_subset_right : V ⊆ Q) P
  rw [union_comm Q P, union_comm V P, hadd] at h₂
  rw [hu] at h₁
  have hc := ncard_union_eq (hd.mono (inter_subset_right : U ⊆ P) (inter_subset_right : V ⊆ Q))
  rw [hu] at hc
  have hu' := BinaryMatroids.indep_iff_rank.mp hI
  have hv' := BinaryMatroids.indep_iff_rank.mp hJ
  change BinaryMatroids.rank M U = U.ncard at hu'
  change BinaryMatroids.rank M V = V.ncard at hv'
  change BinaryMatroids.rank M V + (BinaryMatroids.rank M P + BinaryMatroids.rank M Q) ≤ BinaryMatroids.rank M Q + BinaryMatroids.rank M (P ∪ V) at h₂
  change BinaryMatroids.rank M U + BinaryMatroids.rank M (P ∪ V) ≤ BinaryMatroids.rank M P + BinaryMatroids.rank M T at h₁
  change T.ncard = U.ncard + V.ncard at hc
  exact hT.not_indep (BinaryMatroids.indep_iff_rank.mpr (le_antisymm (rank_le_ncard _ _) (by omega)))

/-- If a shore of an unsplit reduced exact three-cut breaks into two pieces,
at least one of the piece connectivities exceeds one. This applies with either
original shore as the union. -/
theorem no_low_order_partition {M : Matroid (Fin m)} {S : Set (Set (Fin m))}
    (hv : VirtualSeparators M S) {P Q : Set (Fin m)} (hd : Disjoint P Q)
    (hs : Unsplit M S (P ∪ Q))
    (hr : 3 ≤ BinaryMatroids.rank M (P ∪ Q)) (hopp : 3 ≤ BinaryMatroids.rank M (M.E \ (P ∪ Q)))
    (hc : BinaryMatroids.connectivity M (P ∪ Q) = 2)
    (hreduced : ∀ Z, TwoSeparation M Z → ¬ Unsplit M S Z)
    (hp : BinaryMatroids.connectivity M P ≤ 1) (hq : BinaryMatroids.connectivity M Q ≤ 1) : False := by
  have hP := (subset_union_left : P ⊆ P ∪ Q).trans hs.1
  have hQ := (subset_union_right : Q ⊆ P ∪ Q).trans hs.1
  have hs₁ := BinaryMatroids.rank_submod M P Q
  have hs₂ := BinaryMatroids.rank_submod M (M.E \ P) (M.E \ Q)
  have he : (M.E \ P) ∪ (M.E \ Q) = M.E := by
    rw [← sdiff_inter, hd.inter_eq, sdiff_empty]
  have hi : (M.E \ P) ∩ (M.E \ Q) = M.E \ (P ∪ Q) := by ext; simp; tauto
  rw [he, hi] at hs₂
  have hadd : BinaryMatroids.rank M (P ∪ Q) = BinaryMatroids.rank M P + BinaryMatroids.rank M Q := by
    unfold BinaryMatroids.connectivity at hc hp hq
    omega
  have hcv : BinaryMatroids.connectivity M P = 1 ∧ BinaryMatroids.connectivity M Q = 1 := by
    unfold BinaryMatroids.connectivity at hc hp hq ⊢
    omega
  have contained : ∀ T ∈ S, T.ncard = 3 → T ⊆ P ∨ T ⊆ Q ∨ T ⊆ M.E \ (P ∪ Q) := by
    intro T hT h3
    rcases hs.2 T hT h3 with h | h
    · have hcirc : M.IsCircuit T := by
        rcases (hv.2 T hT).2 with h' | h'
        · omega
        · exact h'.2
      exact (circuit_on_one_side hd hadd hcirc h).imp_right Or.inl
    · exact Or.inr (Or.inr h)
  have choosePiece {U : Set (Fin m)} (hu : U ⊆ P ∪ Q) (hcu : BinaryMatroids.connectivity M U = 1)
      (hru : 2 ≤ BinaryMatroids.rank M U) (hv' : Unsplit M S U) : False := by
    have hru' := (hopp.trans (BinaryMatroids.rank_mono M (sdiff_subset_sdiff_right hu)))
    have h2 : TwoSeparation M U := by
      refine ⟨⟨⟨hu.trans hs.1, hru.trans (rank_le_ncard _ _), ?_, by omega⟩, by omega⟩,
        hru, by omega⟩
      exact (by omega : 2 ≤ BinaryMatroids.rank M (M.E \ U)).trans (rank_le_ncard _ _)
    exact hreduced U h2 hv'
  by_cases hbig : 2 ≤ BinaryMatroids.rank M P
  · apply choosePiece subset_union_left hcv.1 hbig
    refine ⟨hP, ?_⟩
    intro T hT ht
    rcases contained T hT ht with h | h | h
    · exact Or.inl h
    · exact Or.inr (subset_sdiff.mpr ⟨h.trans hQ, hd.symm.mono_left h⟩)
    · exact Or.inr (h.trans (sdiff_subset_sdiff_right subset_union_left))
  · apply choosePiece subset_union_right hcv.2 (by omega)
    refine ⟨hQ, ?_⟩
    intro T hT ht
    rcases contained T hT ht with h | h | h
    · exact Or.inr (subset_sdiff.mpr ⟨h.trans hP, hd.mono_left h⟩)
    · exact Or.inl h
    · exact Or.inr (h.trans (sdiff_subset_sdiff_right subset_union_right))

/-- Outside a set of private rows, the selected columns factor through a
small interface. The entire column rank is bounded by the private rows plus
the interface size. -/
private theorem rank_bound_private {I J L : Type} [Fintype J] [Fintype L] [Fintype I]
    (N : Matrix I J ℤ) (R : Set I) (f : L → J) (H : Matrix I (Fin h) ℤ)
    (V : Matrix (Fin h) J ℤ) (hf : ∀ i ∉ R, ∀ l, N i (f l) = (H * V) i (f l)) :
    ((N.map (Int.castRingHom ℚ)).submatrix id f).rank ≤ R.ncard + h := by
  classical
  let D : Matrix I (R ⊕ Fin h) ℤ := fun i ↦ Sum.elim
    (fun a ↦ if i = a.val then 1 else 0) (fun a ↦ if i ∈ R then 0 else H i a)
  let W : Matrix (R ⊕ Fin h) L ℤ := (N.submatrix Subtype.val f).fromRows (V.submatrix id f)
  have heq : N.submatrix id f = D * W := by
    ext i l
    simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    by_cases hi : i ∈ R
    · have hsum : ∑ a : R, D i (.inl a) * W (.inl a) l = N i (f l) := by
        rw [Fintype.sum_eq_single (⟨i,hi⟩ : R)]
        · simp [D,W]
        · intro a ha
          have hn : i ≠ a.val := fun he ↦ ha (Subtype.ext he.symm)
          simp [D,hn]
      rw [hsum]
      simp [D,hi]
    · have hz (a : R) : i ≠ a.val := fun he ↦ hi (he ▸ a.property)
      simpa [D,W,hz,hi, Matrix.mul_apply] using hf i hi l
  let g := Int.castRingHom ℚ
  have hcast := congrArg (Matrix.map · g) heq
  change (N.map g).submatrix id f = (D * W).map g at hcast
  rw [hcast, Matrix.map_mul]
  exact (rank_mul_le_right _ _).trans ((W.map g).rank_le_card_height.trans_eq
    (by simp [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] <;> simp [Nat.card_eq_fintype_card]))

/-- Off-diagonal rank bounds on both sides of an arbitrary labelled matrix
cut bound its matroid connectivity. -/
private theorem cut_bound_blocks {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X)
    (ground : M.E = Set.univ) (R : Set (Fin B.topSize ⊕ Fin B.bottomSize))
    (Z : Set (↥X ⊕ ↥(Xᶜ))) {a b : ℕ}
    (H : Matrix (Fin B.topSize ⊕ Fin B.bottomSize) (Fin a) ℤ)
    (V : Matrix (Fin a) (↥X ⊕ ↥(Xᶜ)) ℤ)
    (H' : Matrix (Fin B.topSize ⊕ Fin B.bottomSize) (Fin b) ℤ)
    (V' : Matrix (Fin b) (↥X ⊕ ↥(Xᶜ)) ℤ)
    (h₁ : ∀ i ∉ R, ∀ j ∈ Z, (fromBlocks B.D B.C 0 B.E) i j = (H * V) i j)
    (h₂ : ∀ i ∈ R, ∀ j ∉ Z, (fromBlocks B.D B.C 0 B.E) i j = (H' * V') i j) :
    BinaryMatroids.connectivity M ((partitionEquiv X) '' Z) ≤ a + b := by
  classical
  let e := partitionEquiv X
  let N := fromBlocks B.D B.C 0 B.E
  have bound {k : ℕ} (T : Set (Fin B.topSize ⊕ Fin B.bottomSize)) (Y : Set (↥X ⊕ ↥(Xᶜ)))
      (K : Matrix (Fin B.topSize ⊕ Fin B.bottomSize) (Fin k) ℤ)
      (F : Matrix (Fin k) (↥X ⊕ ↥(Xᶜ)) ℤ)
      (hf : ∀ i ∉ T, ∀ j ∈ Y, N i j = (K * F) i j) :
      BinaryMatroids.rank M (e '' Y) ≤ T.ncard + k := by
    rw [B.ranks]
    let f (l : e '' Y) := e.symm l.val
    apply rank_bound_private N T f K F
    intro i hi l
    apply hf i hi
    obtain ⟨j,hj,h⟩ := l.property
    simpa [f, ← h] using hj
  have hp := bound R Z H V h₁
  have hq := bound Rᶜ Zᶜ H' V' (fun i hi j hj ↦ h₂ i (by simpa using hi) j hj)
  have he : M.E \ (e '' Z) = e '' Zᶜ := by ext; simp [ground, e.image_compl]
  have hsum : R.ncard + Rᶜ.ncard = B.topSize + B.bottomSize := by
    rw [ncard_add_ncard_compl]
    simp
  change BinaryMatroids.rank M (e '' Z) + BinaryMatroids.rank M (M.E \ (e '' Z)) - BinaryMatroids.rank M M.E ≤ a + b
  rw [he, B.groundRank]
  omega

/-- A group of right columns with private bottom rows and one common upper
direction has connectivity at most one. -/
private theorem right_piece_bound {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (ground : M.E = Set.univ)
    (R : Set (Fin B.bottomSize)) (Z : Set ↥(Xᶜ))
    (hinc : ∀ i j, B.E i j ≠ 0 → (i ∈ R ↔ j ∈ Z))
    (u : Fin B.topSize → ℤ) (v : ↥(Xᶜ) → ℤ)
    (hcol : ∀ j ∈ Z, ∀ i, B.C i j = u i * v j) :
    BinaryMatroids.connectivity M (Subtype.val '' Z) ≤ 1 := by
  classical
  let H : Matrix (Fin B.topSize ⊕ Fin B.bottomSize) (Fin 1) ℤ := fun i _ ↦ Sum.elim u 0 i
  let V : Matrix (Fin 1) (↥X ⊕ ↥(Xᶜ)) ℤ := fun _ ↦ Sum.elim 0 v
  have hr := cut_bound_blocks B ground (Sum.inr '' R) (Sum.inr '' Z) H V
    (0 : Matrix _ (Fin 0) ℤ) 0
  have he : (partitionEquiv X) '' (Sum.inr '' Z) = Subtype.val '' Z := by rw [image_image]; rfl
  rw [he] at hr
  apply hr
  · rintro (i | i) hi _ ⟨j,hj,rfl⟩
    · change B.C i j = (H * V) _ _
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      exact hcol j hj i
    · have hn : i ∉ R := fun h ↦ hi ⟨i,h,rfl⟩
      have hz : B.E i j = 0 := by by_contra he; exact hn ((hinc i j he).mpr hj)
      change B.E i j = (H * V) _ _
      rw [hz, Matrix.mul_apply, Fin.sum_univ_one]
      exact (zero_mul _).symm
  · rintro _ ⟨i,hi,rfl⟩ (j | j) hj
    · simp
    · have hz : B.E i j = 0 := by
        by_contra he
        exact hj ⟨j, (hinc i j he).mp hi, rfl⟩
      simp [hz]

/-- The dual support search takes place on the original upper rows. A group
of these rows with private old columns and one mixed row direction again
exposes a low-order primal cut. -/
private theorem left_piece_bound {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (ground : M.E = Set.univ)
    (R : Set (Fin B.topSize)) (Z : Set ↥X)
    (hinc : ∀ i j, B.D i j ≠ 0 → (i ∈ R ↔ j ∈ Z))
    (u : Fin B.topSize → ℤ) (v : ↥(Xᶜ) → ℤ)
    (hrow : ∀ i ∈ R, ∀ j, B.C i j = u i * v j) :
    BinaryMatroids.connectivity M (Subtype.val '' Z) ≤ 1 := by
  classical
  let H : Matrix (Fin B.topSize ⊕ Fin B.bottomSize) (Fin 1) ℤ := fun i _ ↦ Sum.elim u 0 i
  let V : Matrix (Fin 1) (↥X ⊕ ↥(Xᶜ)) ℤ := fun _ ↦ Sum.elim 0 v
  have hr := cut_bound_blocks B ground (Sum.inl '' R) (Sum.inl '' Z)
    (0 : Matrix _ (Fin 0) ℤ) 0 H V
  have he : (partitionEquiv X) '' (Sum.inl '' Z) = Subtype.val '' Z := by rw [image_image]; rfl
  rw [he] at hr
  apply hr
  · rintro (i | i) hi _ ⟨j,hj,rfl⟩
    · have hz : B.D i j = 0 := by
        by_contra he
        exact hi ⟨i,(hinc i j he).mpr hj,rfl⟩
      simp [hz]
    · simp
  · rintro _ ⟨i,hi,rfl⟩ (j | j) hj
    · have hz : B.D i j = 0 := by
        by_contra he
        exact hj ⟨j,(hinc i j he).mp hi,rfl⟩
      change B.D i j = (H * V) _ _
      rw [hz, Matrix.mul_apply, Fin.sum_univ_one]
      exact (mul_zero _).symm
    · change B.C i j = (H * V) _ _
      rw [Matrix.mul_apply, Fin.sum_univ_one]
      exact hrow i hi j

private theorem no_shore_split {M : Matroid (Fin m)} {S : Set (Set (Fin m))}
    {W : Finset (Fin m)} (Z : Set ↥W) (hv : VirtualSeparators M S)
    (hu : Unsplit M S W) (hc : BinaryMatroids.connectivity M W = 2) (hr : 3 ≤ BinaryMatroids.rank M W)
    (ho : 3 ≤ BinaryMatroids.rank M (M.E \ W)) (hred : ∀ Z, TwoSeparation M Z → ¬ Unsplit M S Z)
    (hp : BinaryMatroids.connectivity M (Subtype.val '' Z) ≤ 1)
    (hq : BinaryMatroids.connectivity M (Subtype.val '' Zᶜ) ≤ 1) : False := by
  have he : Subtype.val '' Z ∪ Subtype.val '' Zᶜ = (W : Set _) := by
    rw [image_union_image_compl_eq_range, Subtype.range_coe]
  have hd := (disjoint_image_iff Subtype.val_injective).mpr (disjoint_compl_right (a := Z))
  exact no_low_order_partition hv hd (he ▸ hu) (he ▸ hr) (he ▸ ho) (he ▸ hc) hred hp hq

theorem right_colored_path {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (ground : M.E = Set.univ)
    {S : Set (Set (Fin m))} (hv : VirtualSeparators M S) (hs : ThreeSeparation M S X)
    (red blue : Set ↥(Xᶜ)) (hd : Disjoint red blue)
    (u₁ u₂ : Fin B.topSize → ℤ) (v₁ v₂ : ↥(Xᶜ) → ℤ)
    (h₁ : ∀ j ∉ blue, ∀ i, B.C i j = u₁ i * v₁ j)
    (h₂ : ∀ j ∉ red, ∀ i, B.C i j = u₂ i * v₂ j) :
    ∃ P : PathMinor B.E, P.col 0 ∈ red ∧ P.col (Fin.last _) ∈ blue ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last _ → P.col j ∉ red ∧ P.col j ∉ blue := by
  have ht : B.E.IsTotallyUnimodular := B.tu.submatrix Sum.inr Sum.inr
  rcases path_or_split B.E ht red blue hd with h | hT
  · exact h
  exfalso
  obtain ⟨T⟩ := hT
  have hy : M.E \ (X : Set _) = (Xᶜ : Finset _) := by ext; simp [ground]
  have hx : M.E \ ((Xᶜ : Finset _) : Set _) = X := by ext; simp [ground]
  obtain ⟨_,hred,huns,hcut,_,_,hr,ho⟩ := hs
  have hc : BinaryMatroids.connectivity M X = 2 := by have := hcut.2; omega
  refine no_shore_split T.cols hv ?_ ?_ (hy ▸ ho) (hx ▸ hr) hred ?_ ?_
  · refine ⟨ground ▸ subset_univ _, fun D hD h3 ↦ ?_⟩
    rw [hx, ← hy]
    exact (huns.2 D hD h3).symm
  · simpa only [← hy, (BinaryMatroids.connectivityLaws M X huns.1).1] using hc
  · apply right_piece_bound B ground T.rows T.cols T.incidence u₁ v₁
    exact fun j hj ↦ h₁ j (fun h ↦ T.blue_outside h hj)
  · apply right_piece_bound B ground T.rowsᶜ T.colsᶜ
      (fun i j h ↦ not_congr (T.incidence i j h)) u₂ v₂
    exact fun j hj ↦ h₂ j (fun h ↦ hj (T.red_subset h))

theorem left_colored_path {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (ground : M.E = Set.univ)
    {S : Set (Set (Fin m))} (hv : VirtualSeparators M S) (hs : ThreeSeparation M S X)
    (red blue : Set (Fin B.topSize)) (hd : Disjoint red blue)
    (u₁ u₂ : Fin B.topSize → ℤ) (v₁ v₂ : ↥(Xᶜ) → ℤ)
    (h₁ : ∀ i ∉ blue, ∀ j, B.C i j = u₁ i * v₁ j)
    (h₂ : ∀ i ∉ red, ∀ j, B.C i j = u₂ i * v₂ j) :
    ∃ P : PathMinor B.D.transpose, P.col 0 ∈ red ∧ P.col (Fin.last _) ∈ blue ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last _ → P.col j ∉ red ∧ P.col j ∉ blue := by
  have ht : B.D.IsTotallyUnimodular := B.tu.submatrix Sum.inl Sum.inl
  rcases path_or_split B.D.transpose ht.transpose red blue hd with h | hT
  · exact h
  exfalso
  obtain ⟨T⟩ := hT
  obtain ⟨_,hred,huns,hcut,_,_,hr,ho⟩ := hs
  apply no_shore_split T.rows hv huns (by have := hcut.2; omega) hr ho hred
  · apply left_piece_bound B ground T.cols T.rows (fun i j hij ↦ (T.incidence j i hij).symm) u₁ v₁
    exact fun i hi ↦ h₁ i (fun h ↦ T.blue_outside h hi)
  · apply left_piece_bound B ground T.colsᶜ T.rowsᶜ
      (fun i j h ↦ not_congr (T.incidence j i h).symm) u₂ v₂
    exact fun i hi ↦ h₂ i (fun h ↦ hi (T.red_subset h))

end ReducedCuts

section InterfaceSigns

open Set

/-- A single additional column above a fixed protected block. -/
def ColumnExtension {I J : Type} (D : Matrix I J ℤ) (x : I → ℤ) : Prop :=
  Polyhedra.TotallyUnimodular (D.fromCols (fun i (_ : Fin 1) ↦ x i))

private theorem ColumnExtension.sign {I J : Type} {D : Matrix I J ℤ} {v : I → ℤ}
    (h : ColumnExtension D v) (u : ℤˣ) : ColumnExtension D (fun i ↦ (u : ℤ) * v i) := by
  let s : J ⊕ Fin 1 → ℤˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ u)
  have hs := Polyhedra.tu_signs h (fun _ ↦ 1) s
  have he : D.fromCols (fun i (_ : Fin 1) ↦ (u : ℤ) * v i) =
      (fun i j ↦ ((1 : ℤˣ) : ℤ) * D.fromCols (fun i (_ : Fin 1) ↦ v i) i j * (s j : ℤ)) := by
    ext i (j | j) <;> simp [s,fromCols,mul_comm]
  unfold ColumnExtension
  rw [he]
  exact hs

private theorem parent_column {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (j : ↥(Xᶜ)) :
    ColumnExtension B.D (B.C.col j) := by
  let g : ↥X ⊕ Fin 1 → ↥X ⊕ ↥(Xᶜ) := Sum.map id (fun _ ↦ j)
  have he : B.D.fromCols (fun i (_ : Fin 1) ↦ B.C i j) =
      (fromBlocks B.D B.C 0 B.E).submatrix Sum.inl g := by ext i (k | k) <;> rfl
  change Polyhedra.TotallyUnimodular (B.D.fromCols (fun i (_ : Fin 1) ↦ B.C i j))
  rw [he]
  exact B.tu.submatrix _ _

/-- Independently orienting the two reference columns preserves their product
with the inverse row signs. -/
private def signedColumns {I : Type} (U : Matrix I (Fin 2) ℤ) (s : Fin 2 → ℤˣ) :
    Matrix I (Fin 2) ℤ := fun i j ↦ U i j * (s j : ℤ)

private def signedRows {J : Type} (V : Matrix (Fin 2) J ℤ) (s : Fin 2 → ℤˣ) :
    Matrix (Fin 2) J ℤ := fun i j ↦ ((s i)⁻¹ : ℤˣ) * V i j

private theorem signedProduct {I J : Type} (U : Matrix I (Fin 2) ℤ)
    (V : Matrix (Fin 2) J ℤ) (s : Fin 2 → ℤˣ) :
    signedColumns U s * signedRows V s = U * V := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  change U i k * (s k : ℤ) * (((s k)⁻¹ : ℤˣ) * V k j) = _
  rw [mul_assoc, ← mul_assoc (s k : ℤ), Units.mul_inv, one_mul]

private theorem signed_minor {I : Type} (U : Matrix I (Fin 2) ℤ) (p : Fin 2 → I)
    (s : Fin 2 → ℤˣ) (h : IsUnit (U.submatrix p id).det) :
    IsUnit ((signedColumns U s).submatrix p id).det := by
  have he : ((signedColumns U s).submatrix p id).det =
      (U.submatrix p id).det * ((s 0 : ℤ) * (s 1 : ℤ)) := by
    simp [det_fin_two, signedColumns]
    ring
  rw [he]
  exact h.mul ((s 0).isUnit.mul (s 1).isUnit)

private theorem oriented_left {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X)
    (c : Fin 2 → ↥(Xᶜ)) (a b : ℤˣ)
    (hx : ColumnExtension B.D (fun i ↦ (a : ℤ) * B.C i (c 0) + (b : ℤ) * B.C i (c 1))) :
    (leftBlock B.D (signedColumns (B.C.submatrix id c) ![a,b]) triangleMatrix).matrix.IsTotallyUnimodular := by
  let U := B.C.submatrix id c
  let t : Fin 2 → ℤˣ := ![a,b]
  apply leftBlock_tu_of_third
  · let g : ↥X ⊕ Fin 2 → ↥X ⊕ ↥(Xᶜ) := Sum.map id c
    have htu := B.tu.submatrix Sum.inl g
    let sign : ↥X ⊕ Fin 2 → ℤˣ := Sum.elim (fun _ ↦ 1) t
    have hz := Polyhedra.tu_signs htu (fun _ ↦ 1) sign
    have he : B.D.fromCols (signedColumns (B.C.submatrix id c) ![a,b]) =
        (fun i j ↦ ((1 : ℤˣ) : ℤ) * (fromBlocks B.D B.C 0 B.E).submatrix Sum.inl g i j * (sign j : ℤ)) := by
      ext i (j | j) <;> simp [fromCols, signedColumns, g, sign, t]
    rw [he]
    exact hz
  · have hneg := hx.sign (-1)
    unfold ColumnExtension at hneg
    convert hneg using 2
    ext i (j | j)
    · rfl
    · simp [fromCols, Matrix.mul_apply, Fin.sum_univ_two, triangleMatrix, signedColumns, mul_comm, add_comm]

private def signedDirection (t : Fin 3) (b : Bool) : Fin 2 → ℤ :=
  if b then rowDirections.col t else -rowDirections.col t

private abbrev InDirection (v : Fin 2 → ℤ) (t : Fin 3) := ∃ b : Bool, v = signedDirection t b

private abbrev RowBound (v : Fin 2 → ℤ) := ∀ j : Fin 3, |(triangleMatrix.transpose *ᵥ v) j| ≤ 1

private theorem class_of_bound (v : Fin 2 → ℤ) (h : RowBound v) :
    v = 0 ∨ ∃ t, InDirection v t := by
  have hsign (j : Fin 2) : v j ∈ Set.range SignType.cast := by
    rw [Polyhedra.sign_iff_abs_le]
    fin_cases j
    · simpa [triangleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 0
    · simpa [triangleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 1
  obtain ⟨a,ha⟩ := hsign 0
  obtain ⟨b,hb⟩ := hsign 1
  have he : v = ![(a : ℤ),(b : ℤ)] := by ext j; fin_cases j <;> simp_all
  rw [he] at h ⊢
  exact (by decide : ∀ a b : SignType, RowBound ![(a : ℤ),(b : ℤ)] →
    (![(a : ℤ),(b : ℤ)] : Fin 2 → ℤ) = 0 ∨ ∃ t, InDirection ![(a : ℤ),(b : ℤ)] t) a b h

private theorem distinct_directions {a b : Fin 3} {w : Fin 2 → ℤ}
    (h : a ≠ b) (ha : InDirection w a) (hb : InDirection w b) : False := by
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨u,he⟩ := hb
  exact (by decide : ∀ a b : Fin 3, a ≠ b → ∀ x y, signedDirection a x ≠ signedDirection b y) a b h s u he

private theorem sign_preserves_direction {t : Fin 3} {w : Fin 2 → ℤ}
    (hw : InDirection w t) (u : ℤˣ) : InDirection ((u : ℤ) • w) t := by
  obtain ⟨b,rfl⟩ := hw
  rcases Int.isUnit_iff.mp u.isUnit with he | he
  · exact ⟨b, by simp [he]⟩
  · exact ⟨!b, by cases b <;> simp [he,signedDirection]⟩

private def directionCoefficient (v : Fin 2 → ℤ) (t : Fin 3) : ℤ :=
  if v = 0 then 0 else if v = rowDirections.col t then 1 else -1

private theorem coefficient_represents {v : Fin 2 → ℤ} {t : Fin 3} (h : v = 0 ∨ InDirection v t) :
    v = directionCoefficient v t • rowDirections.col t := by
  rcases h with rfl | ⟨b,rfl⟩
  · simp [directionCoefficient]
  · exact (by decide : ∀ t b, signedDirection t b =
      directionCoefficient (signedDirection t b) t • rowDirections.col t) t b

private theorem row_action {I J : Type} (U : Matrix I (Fin 2) ℤ) (W : Matrix (Fin 2) J ℤ)
    (i : I) : (U * W).transpose.col i = W.transpose *ᵥ U i := by
  ext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col, mul_comm]

private theorem transpose_parent {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) :
    (fromBlocks B.E.transpose B.C.transpose 0 B.D.transpose).IsTotallyUnimodular := by
  have he : fromBlocks B.E.transpose B.C.transpose 0 B.D.transpose =
      (fromBlocks B.D B.C 0 B.E).transpose.submatrix Sum.swap Sum.swap := by
    ext (i | i) (j | j) <;> rfl
  exact he ▸ B.tu.transpose.submatrix _ _

private theorem extension_in_direction {I J : Type} (D : Matrix I J ℤ)
    (V : Matrix (Fin 2) I ℤ) {w : Fin 2 → ℤ} {t : Fin 3}
    (h : ColumnExtension D (V.transpose *ᵥ w)) (hw : InDirection w t) :
    ColumnExtension D ((V.transpose * rowDirections).col t) := by
  change ColumnExtension D (V.transpose *ᵥ rowDirections.col t)
  obtain ⟨b,rfl⟩ := hw
  cases b with
  | true => exact h
  | false =>
    change ColumnExtension D (V.transpose *ᵥ -(rowDirections.col t)) at h
    rw [mulVec_neg] at h
    simpa using h.sign (-1)

private theorem existing_row {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (U : Matrix (Fin B.topSize) (Fin 2) ℤ)
    (V : Matrix (Fin 2) ↥(Xᶜ) ℤ) (huv : B.C = U * V) (i : Fin B.topSize) :
    ColumnExtension B.E.transpose (V.transpose *ᵥ U i) := by
  rw [← row_action, ← huv]
  let g : Fin B.bottomSize ⊕ Fin 1 → Fin B.bottomSize ⊕ Fin B.topSize :=
    Sum.map id (fun _ ↦ i)
  have he : B.E.transpose.fromCols (fun j (_ : Fin 1) ↦ B.C i j) =
      (fromBlocks B.E.transpose B.C.transpose 0 B.D.transpose).submatrix Sum.inl g := by
    ext j (k | k) <;> rfl
  change Polyhedra.TotallyUnimodular (B.E.transpose.fromCols (fun j (_ : Fin 1) ↦ B.C i j))
  rw [he]
  exact (transpose_parent B).submatrix _ _

private theorem original_row_bound {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (U : Matrix (Fin B.topSize) (Fin 2) ℤ)
    (hl : (leftBlock B.D U triangleMatrix).matrix.IsTotallyUnimodular) (i : Fin B.topSize) :
    RowBound (U i) := by
  intro t
  rw [← row_action]
  exact (Polyhedra.sign_iff_abs_le _).mp (hl.apply i (.inr t))

/-- Contract one upper support path in both the parent and the left factor.
Its terminal row has the prescribed two nonzero endpoint coefficients, the
right protected extension is TU, and the left triangle bounds all three entries. -/
private theorem contracted_row {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (U : Matrix (Fin B.topSize) (Fin 2) ℤ)
    (V : Matrix (Fin 2) ↥(Xᶜ) ℤ) (huv : B.C = U * V)
    (hl : (leftBlock B.D U triangleMatrix).matrix.IsTotallyUnimodular)
    (P : PathMinor B.D.transpose) (hzero : ∀ j, j ≠ 0 → j ≠ Fin.last _ → U (P.col j) = 0) :
    ∃ u : ℤˣ, let w := (u : ℤ) • U (P.col 0) + U (P.col (Fin.last _))
      ColumnExtension B.E.transpose (V.transpose *ᵥ w) ∧ RowBound w := by
  obtain ⟨u,hu⟩ := P.contract
  let w := (u : ℤ) • U (P.col 0) + U (P.col (Fin.last _))
  have contract {I J : Type} (D : Matrix I J ℤ) (F : Matrix (Fin 2) I ℤ)
      (ht : Polyhedra.TotallyUnimodular (fromBlocks D (U * F).transpose 0 B.D.transpose)) :
      ColumnExtension D (F.transpose *ᵥ w) := by
    have he := hu D (U * F).transpose ht (fun j h₀ hₙ ↦ by rw [row_action, hzero j h₀ hₙ, mulVec_zero])
    change ColumnExtension D _ at he
    convert he using 1
    funext i
    rw [show w = _ from rfl, mulVec_add, mulVec_smul]
    change (u : ℤ) * (F.transpose *ᵥ U (P.col 0)) i + (F.transpose *ᵥ U (P.col (Fin.last _))) i = _
    rw [← row_action, ← row_action]
    rfl
  refine ⟨u,contract _ V (huv ▸ transpose_parent B),?_⟩
  let Z : Matrix (Fin 3) (Fin 0) ℤ := 0
  have hsub : fromBlocks Z (U * triangleMatrix).transpose 0 B.D.transpose =
      (leftBlock B.D U triangleMatrix).matrix.transpose.submatrix Sum.swap
        (Sum.elim Fin.elim0 id) := by
    ext (i | i) (j | j)
    · exact Fin.elim0 j
    · rfl
    · exact Fin.elim0 j
    · rfl
  have hz := contract Z triangleMatrix (hsub ▸ hl.transpose.submatrix _ _)
  intro t
  change (Z.fromCols (fun i (_ : Fin 1) ↦ (triangleMatrix.transpose *ᵥ w) i)).IsTotallyUnimodular at hz
  exact (Polyhedra.sign_iff_abs_le _).mp (hz.apply t (.inr 0))

private theorem all_right_directions {M : Matroid (Fin m)} {X : Finset (Fin m)}
    {A : Matrix (Fin r) (Fin m) ℤ} (B : CutBlocks A M X) (ground : M.E = univ)
    {S : Set (Set (Fin m))} (hv : VirtualSeparators M S) (hs : ThreeSeparation M S X)
    (U : Matrix (Fin B.topSize) (Fin 2) ℤ) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ)
    (huv : B.C = U * V) (hl : (leftBlock B.D U triangleMatrix).matrix.IsTotallyUnimodular)
    (t : Fin 3) : ColumnExtension B.E.transpose ((V.transpose * rowDirections).col t) := by
  classical
  by_cases ht : ∃ i, InDirection (U i) t
  · obtain ⟨i,hi⟩ := ht
    exact extension_in_direction _ V (existing_row B U V huv i) hi
  let a := t + 1
  let b := t + 2
  let red : Set (Fin B.topSize) := {i | InDirection (U i) a}
  let blue : Set (Fin B.topSize) := {i | InDirection (U i) b}
  have hd : Disjoint red blue := by
    apply Set.disjoint_left.mpr
    intro i ha hb
    exact distinct_directions ((by decide : ∀ t : Fin 3, t+1 ≠ t+2) t) ha hb
  have hclasses (i) : U i = 0 ∨ i ∈ red ∨ i ∈ blue := by
    rcases class_of_bound _ (original_row_bound B U hl i) with h | hex
    · exact Or.inl h
    obtain ⟨d,hd'⟩ := hex
    rcases (by decide : ∀ t d : Fin 3, d = t ∨ d = t+1 ∨ d = t+2) t d with he | he | he
    · exact False.elim (ht ⟨i,he ▸ hd'⟩)
    · exact Or.inr (Or.inl (show InDirection (U i) (t+1) from he ▸ hd'))
    · exact Or.inr (Or.inr (show InDirection (U i) (t+2) from he ▸ hd'))
  have represent (i) (d : Fin 3) (h : U i = 0 ∨ InDirection (U i) d) (j) :
      B.C i j = directionCoefficient (U i) d * (V.transpose * rowDirections) j d := by
    have he := congrArg ((V.transpose *ᵥ ·)) (coefficient_represents h)
    rw [mulVec_smul] at he
    have hc := row_action U V i
    rw [← huv] at hc
    exact congrFun (hc.trans he) j
  obtain ⟨P,hfirst,hlast,hinner⟩ := left_colored_path B ground hv hs red blue hd
    (fun i ↦ directionCoefficient (U i) a) (fun i ↦ directionCoefficient (U i) b)
    ((V.transpose * rowDirections).col a) ((V.transpose * rowDirections).col b)
    (fun i hi ↦ represent i a (by rcases hclasses i with h | h | h
                                  · exact Or.inl h
                                  · exact Or.inr h
                                  · exact False.elim (hi h)))
    (fun i hi ↦ represent i b (by rcases hclasses i with h | h | h
                                  · exact Or.inl h
                                  · exact False.elim (hi h)
                                  · exact Or.inr h))
  obtain ⟨u,hext,hbound⟩ := contracted_row B U V huv hl P (fun j h₀ hₙ ↦
    (hclasses (P.col j)).resolve_right (not_or.mpr (hinner j h₀ hₙ)))
  apply extension_in_direction _ V hext
  obtain ⟨s₀,h₀⟩ := sign_preserves_direction hfirst u
  obtain ⟨sₙ,hₙ⟩ := hlast
  change RowBound ((u : ℤ) • U (P.col 0) + U (P.col (Fin.last _))) at hbound
  rw [h₀,hₙ] at hbound ⊢
  exact (by decide : ∀ t : Fin 3, ∀ x y : Bool,
    RowBound (signedDirection (t+1) x + signedDirection (t+2) y) →
      InDirection (signedDirection (t+1) x + signedDirection (t+2) y) t) t s₀ sₙ hbound

end InterfaceSigns

namespace Tape

open IntegerTape

/-- A compositional run bound with separate tape steps and numerical
operations. Every intermediate rational write has size at most three. -/
def Run (p : Program) (s z : Store) (time arithmetic : ℕ) : Prop :=
  ∃ t : Trace, Executes p s t z ∧ t.length ≤ time ∧ t.countP isArithmetic ≤ arithmetic ∧ WritesFit t 3

theorem Run.mono {p s z n a m b} (h : Run p s z n a) (hn : n ≤ m) (ha : a ≤ b) : Run p s z m b := by
  obtain ⟨t,r,ht,hc,hw⟩ := h
  exact ⟨t,r,ht.trans hn,hc.trans ha,hw⟩

private theorem writes_cons {e : Event} {t : Trace} (he : ∀ q ∈ e.rationals, RationalTape.ratSize q ≤ 3)
    (ht : WritesFit t 3) : WritesFit (e :: t) 3 := by
  intro f hf q hq
  rcases List.mem_cons.mp hf with rfl | hf
  · exact he q hq
  · exact ht _ hf _ hq

private theorem writes_append {t u : Trace} (ht : WritesFit t 3) (hu : WritesFit u 3) :
    WritesFit (t ++ u) 3 := by
  intro e he
  exact (List.mem_append.mp he).elim (ht e) (hu e)

theorem seq {p q s u z n a m b} (h : Run p s u n a) (g : Run q u z m b) :
    Run (.seq p q) s z (1+n+m) (a+b) := by
  obtain ⟨t,ht,h₁,c₁,w₁⟩ := h
  obtain ⟨v,hv,h₂,c₂,w₂⟩ := g
  refine ⟨.base .tick :: (t++v),.next rfl (reach_trans (reach_suffix ht [some q]) hv),?_,?_,
    writes_cons (by simp [Event.rationals,RationalTape.Event.rational]) (writes_append w₁ w₂)⟩
  · simp; omega
  · simpa [isArithmetic] using Nat.add_le_add c₁ c₂

theorem branch {p q s z n a} (h : Run (if s.flag then p else q) s z n a) :
    Run (.branch p q) s z (1+n) a := by
  obtain ⟨t,r,ht,hc,hw⟩ := h
  exact ⟨.base .tick :: t,.next rfl r,by simp; omega,by simpa [isArithmetic],
    writes_cons (by simp [Event.rationals,RationalTape.Event.rational]) hw⟩

theorem stop (p : Program) (s : Store) (hs : s.flag = false) : Run (.loop p) s s 1 0 :=
  ⟨[.base .tick], .next (by simp [IntegerTape.step,hs]) (.refl _ _),le_rfl,by decide,
    by simp [WritesFit, Event.rationals,RationalTape.Event.rational]⟩

theorem iter {p s u z n a m b} (hs : s.flag = true) (h : Run p s u n a)
    (g : Run (.loop p) u z m b) : Run (.loop p) s z (1+n+m) (a+b) := by
  obtain ⟨t,ht,h₁,c₁,w₁⟩ := h
  obtain ⟨v,hv,h₂,c₂,w₂⟩ := g
  refine ⟨.base .tick :: (t++v),.next (by simp [IntegerTape.step,hs])
    (reach_trans (reach_suffix ht [some (.loop p)]) hv),?_,?_,
    writes_cons (by simp [Event.rationals,RationalTape.Event.rational]) (writes_append w₁ w₂)⟩
  · simp; omega
  · simpa [isArithmetic] using Nat.add_le_add c₁ c₂

abbrev op (i : RationalTape.Instr) : Program := .op (.base i)

theorem one {p : Program} {s z : Store} {e : Event}
    (h : IntegerTape.step none s [some p] = .next e z []) (a : ℕ)
    (hc : [e].countP isArithmetic ≤ a) (hw : ∀ q ∈ e.rationals, RationalTape.ratSize q ≤ 3) :
    Run p s z 1 a :=
  ⟨[e],.next h (.refl _ _), le_rfl,hc,writes_cons hw (by simp [WritesFit])⟩

theorem skip (s : Store) : Run .skip s s 1 0 :=
  one (e := .base .tick) rfl 0 (by decide) (by simp [Event.rationals,RationalTape.Event.rational])

end Tape

namespace BitCompiler

open IntegerTape
open RationalTape (Tape Dir)
open Turing.MultiTapeTM

set_option backward.isDefEq.respectTransparency false

/-- The first four bit tapes are reserved for the input and output routines.
Each track of the finite control has a distinct tape above them. -/
private noncomputable def port {L : Type} [Fintype L] (l : L) := 4 + (Fintype.equivFin L l).val

private theorem port_injective {L : Type} [Fintype L] : Function.Injective (port (L := L)) :=
  fun _ _ h ↦ (Fintype.equivFin L).injective (Fin.ext (Nat.add_left_cancel h))

private structure Local (L : Type) where
  mem : L → RationalTape.Tape Bool
  buf : Word
  flag : Bool

private noncomputable def render {L : Type} [Fintype L] (s : Store) (x : Local L) : Store :=
  {s with bit := Function.extend port x.mem s.bit, queryRev := x.buf, flag := x.flag}

private theorem extend_write {L : Type} [Fintype L] [DecidableEq L] (s : Store) (x : Local L)
    (l : L) (v : RationalTape.Tape Bool) :
    Function.update (Function.extend port x.mem s.bit) (port l) v =
    Function.extend port (Function.update x.mem l v) s.bit := by
  funext i
  by_cases hi : ∃ k : L, port k = i
  · obtain ⟨k,rfl⟩ := hi
    by_cases hk : k = l <;> simp [hk,port_injective.extend_apply,port_injective.eq_iff]
  · have hn : i ≠ port l := fun h ↦ hi ⟨l,h.symm⟩
    simp [hn,Function.extend_apply' _ _ _ hi]

private def blank : RationalTape.Tape Bool := ⟨0,fun _ ↦ false⟩

private theorem render_empty {L : Type} [Fintype L] (s : Store) (h : RationalTape.Fresh 4 s) :
    render s (⟨fun _ ↦ blank,s.queryRev,s.flag⟩ : Local L) = s := by
  have he : Function.extend (port (L := L)) (fun _ ↦ blank) s.bit = s.bit := by
    funext i
    by_cases hi : ∃ k : L, port k = i
    · obtain ⟨k,rfl⟩ := hi
      rw [port_injective.extend_apply]
      obtain ⟨hp,hc⟩ := h (port k) (Nat.le_add_right ..)
      cases ht : s.bit (port k)
      simp only [ht] at hp hc
      unfold blank
      congr 1
      · exact hp.symm
      · exact funext (fun j ↦ (hc j).symm)
    · exact Function.extend_apply' _ _ _ hi
  simp [render,he]

private def Fixed {L : Type} [Fintype L] (f : Local L → Local L) : Prop :=
  ∃ p : Program, OracleFree p ∧ ∃ n, ∀ s x, Tape.Run p (render s x) (render s (f x)) n 0

private theorem compose {L : Type} [Fintype L] {f g : Local L → Local L}
    (hf : Fixed f) (hg : Fixed g) : Fixed (g ∘ f) := by
  obtain ⟨p,hp,n,rp⟩ := hf
  obtain ⟨q,hq,m,rq⟩ := hg
  exact ⟨.seq p q,⟨hp,hq⟩,_,fun s x ↦ Tape.seq (rp s x) (rq s (f x))⟩

private theorem chooseBranch {L : Type} [Fintype L] {f g : Local L → Local L}
    (hf : Fixed f) (hg : Fixed g) : Fixed (fun x ↦ if x.flag then f x else g x) := by
  obtain ⟨p,hp,n,rp⟩ := hf
  obtain ⟨q,hq,m,rq⟩ := hg
  refine ⟨.branch p q,⟨hp,hq⟩,1+max n m,fun s x ↦ Tape.branch ?_⟩
  change Tape.Run (if x.flag then p else q) _ _ _ _
  cases he : x.flag <;> simp only [he,Bool.false_eq_true,↓reduceIte]
  · exact (rq s x).mono (le_max_right ..) le_rfl
  · exact (rp s x).mono (le_max_left ..) le_rfl

private theorem nop {L : Type} [Fintype L] : Fixed (id : Local L → _) :=
  ⟨.skip,trivial,1,fun s x ↦ Tape.skip (render s x)⟩

private theorem tick {p : Program} {s z : Store}
    (h : step none s [some p] = .next (.base .tick) z []) : Tape.Run p s z 1 0 :=
  Tape.one h 0 (by decide) (by simp [Event.rationals,RationalTape.Event.rational])

private theorem flag {L : Type} [Fintype L] (b : Bool) : Fixed (fun x : Local L ↦ {x with flag := b}) :=
  ⟨Tape.op (.setFlag b),trivial,1,fun _ _ ↦ tick rfl⟩

private theorem read {L : Type} [Fintype L] (l : L) :
    Fixed (fun x : Local L ↦ {x with flag := (x.mem l).read}) := by
  refine ⟨Tape.op (.bitRead (port l)),trivial,1,fun s x ↦ tick ?_⟩
  simp [IntegerTape.step,IntegerTape.primitive,RationalTape.primitive,render,port_injective.extend_apply]

private theorem write {L : Type} [Fintype L] [DecidableEq L] (l : L) :
    Fixed (fun x : Local L ↦ {x with mem := Function.update x.mem l ((x.mem l).write x.flag)}) := by
  refine ⟨Tape.op (.bitWrite (port l)),trivial,1,fun s x ↦ tick ?_⟩
  simp [IntegerTape.step,IntegerTape.primitive,RationalTape.primitive,render,port_injective.extend_apply,extend_write]

private theorem move {L : Type} [Fintype L] [DecidableEq L] (l : L) (d : Dir) :
    Fixed (fun x : Local L ↦ {x with mem := Function.update x.mem l ((x.mem l).move d)}) := by
  refine ⟨Tape.op (.bitMove (port l) d),trivial,1,fun s x ↦ tick ?_⟩
  simp [IntegerTape.step,IntegerTape.primitive,RationalTape.primitive,render,port_injective.extend_apply,extend_write]

private theorem pop {L : Type} [Fintype L] :
    Fixed (fun x : Local L ↦ {x with buf := x.buf.tail, flag := x.buf.headD false}) :=
  ⟨Tape.op .pop,trivial,1,fun _ _ ↦ tick rfl⟩

private theorem pending {L : Type} [Fintype L] :
    Fixed (fun x : Local L ↦ {x with flag := !x.buf.isEmpty}) :=
  ⟨Tape.op .pending,trivial,1,fun _ _ ↦ tick rfl⟩

private theorem push {L : Type} [Fintype L] :
    Fixed (fun x : Local L ↦ {x with buf := x.flag :: x.buf}) :=
  ⟨Tape.op .push,trivial,1,fun _ x ↦ Tape.one (e := .base (.writeBit x.flag)) rfl 0
    (by cases x.flag <;> decide) (by simp [Event.rationals,RationalTape.Event.rational])⟩

private structure Action where
  write : Option Bool := none
  move : Option Dir := none

private def Action.apply (a : Action) (t : RationalTape.Tape Bool) : RationalTape.Tape Bool :=
  let u := a.write.elim t t.write
  a.move.elim u u.move

private structure Update (L : Type) where
  tapes : L → Action
  flag : Bool

private def Update.apply {L} (a : Update L) (x : Local L) : Local L :=
  {x with mem := fun l ↦ (a.tapes l).apply (x.mem l), flag := a.flag}

private theorem act_on_one {L : Type} [Fintype L] [DecidableEq L] (l : L) (a : Action) :
    Fixed (fun x : Local L ↦ {x with
      mem := Function.update x.mem l (a.apply (x.mem l))
      flag := a.write.getD x.flag}) := by
  rcases a with ⟨_ | b,_ | d⟩
  · simp only [Action.apply,Option.elim_none,Option.getD_none,Function.update_eq_self]
    exact nop
  · exact move l d
  · exact compose (flag b) (write l)
  · convert compose (compose (flag b) (write l)) (move l d) using 1
    funext x
    simp [Function.comp_def,Action.apply,Function.update_idem]

private theorem act {L : Type} [Fintype L] [DecidableEq L] (a : Update L) : Fixed a.apply := by
  classical
  have partialAct (ls : List L) (hn : ls.Nodup) :
      Fixed (fun x : Local L ↦ {x with
        mem := fun l ↦ if l ∈ ls then (a.tapes l).apply (x.mem l) else x.mem l, flag := a.flag}) := by
    induction ls with
    | nil => simpa using flag (L := L) a.flag
    | cons i ls ih =>
      obtain ⟨hi,hn'⟩ := List.nodup_cons.mp hn
      convert compose (act_on_one i (a.tapes i)) (ih hn') using 1
      funext x
      simp only [Function.comp_apply,Local.mk.injEq,and_true]
      funext l
      by_cases he : l = i <;> simp [he,hi]
  unfold Update.apply
  simpa using partialAct Finset.univ.toList (Finset.nodup_toList _)

private def seen {L} (x : Local L) : L → Bool := fun l ↦ (x.mem l).read

/-- Compile a table on finitely many simultaneous reads. Its branch program
may inspect the buffer and emit, and its own final flag controls the next step. -/
private theorem dispatch {L : Type} [Fintype L] [DecidableEq L]
    (F : (L → Bool) → Local L → Local L) (hf : ∀ bits, Fixed (F bits))
    (hflag : ∀ bits x b, F bits {x with flag := b} = F bits x) :
    Fixed (fun x ↦ F (seen x) x) := by
  classical
  have scan (ls : List L) (acc : L → Bool) :
      Fixed (fun x : Local L ↦ F (fun l ↦ if l ∈ ls then seen x l else acc l) x) := by
    induction ls generalizing acc with
    | nil => simpa using hf acc
    | cons i ls ih =>
      convert compose (read i) (chooseBranch (ih (Function.update acc i true))
        (ih (Function.update acc i false))) using 1
      funext x
      simp only [Function.comp_apply,seen,hflag]
      cases he : (x.mem i).read <;> simp only [he,Bool.false_eq_true,↓reduceIte]
      all_goals
        congr 1
        funext l
        by_cases h : l = i <;> by_cases h' : l ∈ ls <;> simp [h,h',seen,he]
  simpa using scan Finset.univ.toList (fun _ ↦ false)

private inductive InputTrack | left | right | data deriving DecidableEq, Fintype
private inductive WorkTrack | side | origin | cell (side value : Bool) deriving DecidableEq, Fintype
private inductive Track (k : ℕ) (S : Type) | input (j : InputTrack) | work (i : Fin k) (j : WorkTrack)
  | state (q : S) deriving DecidableEq, Fintype

private def flagTape (b : Bool) : RationalTape.Tape Bool := ⟨0,fun i ↦ decide (i = 0) && b⟩

private def tapeAddress (neg : Bool) (i : ℕ) : ℤ := if neg then .negSucc i else .ofNat i
private def tapeOffset : ℤ → ℕ | .ofNat i | .negSucc i => i

private def workCell (value : Bool) (x : Option Bool) := if value then x.getD false else x.isSome

private def workTape (mem : ℤ → Option Bool) (p : ℤ) : WorkTrack → RationalTape.Tape Bool
  | .side => flagTape (decide (p < 0))
  | .origin => ⟨tapeOffset p, fun i ↦ decide (i = 0)⟩
  | .cell n v => ⟨tapeOffset p, fun i ↦ workCell v (mem (tapeAddress n i))⟩

private def workValue (w : WorkTrack → Bool) : Option Bool :=
  if w (.cell (w .side) false) then some (w (.cell (w .side) true)) else none

private theorem workValue_correct (mem : ℤ → Option Bool) (p : ℤ) :
    workValue (fun k ↦ (workTape mem p k).read) = mem p := by
  have he : tapeAddress (decide (p < 0)) (tapeOffset p) = p := by
    cases p <;> simp [tapeOffset,tapeAddress]
  simp only [workValue,workTape,RationalTape.Tape.read,flagTape,decide_true,Bool.true_and,he,workCell,
    Bool.false_eq_true,↓reduceIte]
  cases mem p <;> rfl

/-- At the seam between integer positions zero and minus one, the stored
unsigned offset remains zero and the active half changes. -/
private def walkHead (neg origin : Bool) : SignType → Bool × Option Dir
  | .zero => (neg,none)
  | .pos => if neg then (if origin then (false,none) else (true,some .left)) else (false,some .right)
  | .neg => if neg then (true,some .right) else (if origin then (true,none) else (false,some .left))

private def moved (p : ℕ) : Option Dir → ℕ
  | none => p | some .left => p-1 | some .right => p+1

private theorem walkHead_correct (p : ℤ) (d : SignType) :
    let a := walkHead (decide (p < 0)) (decide (tapeOffset p = 0)) d
    a.1 = decide (p + (d : ℤ) < 0) ∧ moved (tapeOffset p) a.2 = tapeOffset (p + (d : ℤ)) := by
  have offsetSpec (i : ℤ) : (tapeOffset i : ℤ) = if i < 0 then -i-1 else i := by
    cases i <;> simp [tapeOffset,Int.negSucc_eq] <;> omega
  have hp := offsetSpec p
  have hq := offsetSpec (p + (d : ℤ))
  cases d <;> simp only [SignType.cast] at * <;>
    by_cases h : p < 0 <;> by_cases hz : tapeOffset p = 0 <;>
    simp [walkHead,moved,h,hz] <;> split_ifs at * <;> omega

private def workAction (r : WorkTrack → Bool) (a : Option (Option Bool) × SignType) : WorkTrack → Action :=
  let m := walkHead (r .side) (r .origin) a.2
  fun | .side => ⟨some m.1,none⟩ | .origin => ⟨none,m.2⟩
      | .cell n v => ⟨if n = r .side then a.1.map (workCell v) else none,m.2⟩

private theorem tape_ext {α : Type} {s t : RationalTape.Tape α}
    (hp : s.pos = t.pos) (hc : ∀ i, s.cell i = t.cell i) : s = t := by
  cases s; cases t
  congr 1
  exact funext hc

private theorem after_pos (a : Action) (t : RationalTape.Tape Bool) :
    (a.apply t).pos = moved t.pos a.move := by
  rcases a with ⟨_ | w,_ | (_ | _)⟩ <;> rfl

private theorem after_cell (a : Action) (t : RationalTape.Tape Bool) (i : ℕ) :
    (a.apply t).cell i = if i = t.pos then a.write.getD (t.cell i) else t.cell i := by
  rcases a with ⟨_ | w,_ | (_ | _)⟩ <;> by_cases h : i = t.pos <;>
    simp [Action.apply,RationalTape.Tape.move,RationalTape.Tape.write,h]

private theorem workAction_correct (g : ℤ → Option Bool) (p : ℤ)
    (a : Option (Option Bool) × SignType) (j : WorkTrack) :
    (workAction (fun l ↦ (workTape g p l).read) a j).apply (workTape g p j) =
      workTape (a.1.elim g (Function.update g p)) (p + (a.2 : ℤ)) j := by
  obtain ⟨hs,hp⟩ := walkHead_correct p a.2
  cases j with
  | side =>
    apply tape_ext
    · rfl
    intro i
    by_cases he : i = 0 <;> simp [after_cell,workAction,workTape,flagTape,RationalTape.Tape.read,hs,he]
  | origin =>
    apply tape_ext _ (fun i ↦ ?_)
    · simpa [after_pos,workAction,workTape,flagTape,RationalTape.Tape.read] using hp
    · simp [after_cell,workAction,workTape]
  | cell n v =>
    apply tape_ext _ (fun i ↦ ?_)
    · simpa [after_pos,workAction,workTape,flagTape,RationalTape.Tape.read] using hp
    · have he : tapeAddress n i = p ↔ n = decide (p < 0) ∧ i = tapeOffset p := by
        cases p <;> cases n <;> simp [tapeAddress,tapeOffset]
      rcases a with ⟨_ | w,d⟩ <;> by_cases h₁ : n = decide (p < 0) <;> by_cases h₂ : i = tapeOffset p <;>
        simp_all [after_cell,workAction,workTape,RationalTape.Tape.read,flagTape,Function.update_apply]

private def inputBit (w : Word) : ℕ → Bool
  | 0 => false | i+1 => w[i]?.getD false

private def inputCells (w : Word) : InputTrack → ℕ → Bool
  | .left => fun i ↦ decide (i = 0)
  | .right => fun i ↦ decide (i = w.length + 1)
  | .data => inputBit w

private def inputValue (r : InputTrack → Bool) : Option Bool :=
  if r .left || r .right then none else some (r .data)

private theorem inputValue_correct {k S w} (c : Turing.Cfg k Bool S w) :
    inputValue (fun j ↦ inputCells w j c.inputPos.val) = c.inputSymbol := by
  have hp := c.inputPos.isLt
  by_cases h₀ : c.inputPos.val = 0
  · rw [Turing.inputSymbol_eq_none_of_boundary (.inl h₀)]
    simp [inputValue,inputCells,h₀]
  by_cases hₙ : c.inputPos.val = w.length+1
  · rw [Turing.inputSymbol_eq_none_of_boundary (.inr hₙ)]
    simp [inputValue,inputCells,hₙ]
  rw [Turing.inputSymbolInner (p := c.inputPos.val-1) (by omega) (by omega)]
  simp only [inputValue,inputCells,h₀,hₙ,decide_false,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  have he : c.inputPos.val = (c.inputPos.val-1)+1 := by omega
  conv_lhs => rw [he]
  simp [inputBit,List.getElem?_eq_getElem (by omega : c.inputPos.val-1 < w.length)]

private def inputMotion (r : InputTrack → Bool) : SignType → Option Dir
  | .zero => none | .neg => some .left | .pos => if r .right then none else some .right

private theorem inputMotion_correct {w : Word} (p : Fin (w.length+2)) (d : SignType) :
    moved p.val (inputMotion (fun j ↦ inputCells w j p.val) d) = (Turing.moveInputPos p d).val := by
  have hp := p.isLt
  have h := Turing.val_moveInputPos_eq p d
  cases d <;> simp [inputMotion,inputCells,moved,SignType.cast] at * <;>
    (try split) <;> simp_all [moved] <;> omega

private def inputTape (w : Word) (p : ℕ) (j : InputTrack) : RationalTape.Tape Bool := ⟨p,inputCells w j⟩

private noncomputable def stateValue {S : Type} (bits : S → Bool) : Option S := by
  classical exact if h : ∃ q, bits q = true then some h.choose else none

private theorem stateValue_correct {S : Type} [DecidableEq S] (q : Option S) :
    stateValue (fun s ↦ decide (q = some s)) = q := by
  classical
  cases q with
  | none => simp [stateValue]
  | some q =>
    unfold stateValue
    split
    · rename_i h
      simpa using h.choose_spec.symm
    · rename_i h
      exact (h ⟨q,by simp⟩).elim

private def snapshot {k S w} [DecidableEq S] (c : Turing.Cfg k Bool S w) : Local (Track k S) :=
  ⟨fun | .input j => inputTape w c.inputPos.val j
       | .work i j => workTape (c.workTapes i) (c.workTapePos i) j
       | .state q => flagTape (decide (c.state = some q)),
    c.output.reverse,c.state.isSome⟩

private noncomputable def action {k S} [DecidableEq S] (tm : Turing.MultiTapeTM k Bool S)
    (bits : Track k S → Bool) : Update (Track k S) × Option Bool :=
  match stateValue (fun q ↦ bits (.state q)) with
  | none => (⟨fun _ ↦ {},false⟩,none)
  | some q =>
    let a := tm.tr q (inputValue (fun j ↦ bits (.input j))) (fun i ↦ workValue (fun j ↦ bits (.work i j)))
    (⟨fun | .input _ => ⟨none,inputMotion (fun j ↦ bits (.input j)) a.inputTape⟩
          | .work i j => workAction (fun l ↦ bits (.work i l)) (a.workTapes i) j
          | .state j => ⟨some (decide (a.state = some j)),none⟩, a.state.isSome⟩,a.output)

private def advance {L} (a : Update L × Option Bool) (x : Local L) : Local L :=
  a.1.apply {x with buf := a.2.toList ++ x.buf}

private theorem compiled_step {k S} [Fintype S] [DecidableEq S] (tm : Turing.MultiTapeTM k Bool S) :
    Fixed (fun x ↦ advance (action tm (seen x)) x) := by
  apply dispatch (fun bits x ↦ advance (action tm bits) x)
  · intro bits
    obtain ⟨a,_ | b⟩ := action tm bits
    · exact act a
    · convert compose (compose (flag b) push) (act a) using 1
      rfl
  · intros
    rfl

private theorem set_flagTape (b v : Bool) :
    (Action.mk (some v) none).apply (flagTape b) = flagTape v := by
  apply tape_ext
  · rfl
  intro i
  by_cases hi : i = 0 <;> simp [after_cell,flagTape,hi]

private theorem step_correct {k S w} [DecidableEq S] (tm : Turing.MultiTapeTM k Bool S)
    (c : Turing.Cfg k Bool S w) {q : S} (hq : c.state = some q) :
    advance (action tm (seen (snapshot c))) (snapshot c) = snapshot (tm.step c) := by
  let bits := seen (snapshot c)
  let a := tm.tr q c.inputSymbol c.workTapeSymbols
  have hs : stateValue (fun s ↦ bits (.state s)) = some q := by
    simpa [bits,seen,snapshot,RationalTape.Tape.read,flagTape] using (stateValue_correct c.state).trans hq
  have hin : inputValue (fun j ↦ bits (.input j)) = c.inputSymbol := inputValue_correct c
  have hw : (fun i ↦ workValue (fun j ↦ bits (.work i j))) = c.workTapeSymbols :=
    funext fun i ↦ workValue_correct _ _
  change advance (action tm bits) _ = _
  rw [tm.step_of_state hq]
  have hrev (o : Option Bool) : o.toList.reverse = o.toList := by cases o <;> rfl
  simp only [action,hs,hin,hw,advance,Update.apply,snapshot,Local.mk.injEq,Turing.Action.apply,
    List.reverse_append,hrev,and_self,and_true]
  funext l
  cases l with
  | input j =>
    apply tape_ext _ (fun i ↦ ?_)
    · exact (after_pos _ _).trans (inputMotion_correct _ _)
    · simp [after_cell,inputTape]
  | work i j =>
    have he := workAction_correct (c.workTapes i) (c.workTapePos i) (a.workTapes i) j
    dsimp only [bits,seen,snapshot]
    cases ha : ((tm.tr q c.inputSymbol c.workTapeSymbols).workTapes i).1 <;>
      simpa only [a,ha,Option.elim_none,Option.elim_some] using he
  | state j => exact set_flagTape _ _

private def initialMem {k S} [DecidableEq S] (q : S) (ip : InputTrack → RationalTape.Tape Bool) :
    Track k S → RationalTape.Tape Bool
  | .input j => ip j
  | .work _ j => workTape (fun _ ↦ none) 0 j
  | .state s => flagTape (decide (q = s))

private def loadInput (raw : Word) (j : InputTrack) : RationalTape.Tape Bool :=
  ⟨raw.length + 1, match j with
   | .left => fun i ↦ decide (i = 0) | .right => fun _ ↦ false | .data => inputBit raw⟩

private def loading {k S} [DecidableEq S] (q : S) (raw buf : Word) : Local (Track k S) :=
  ⟨initialMem q (loadInput raw),buf,true⟩

private def ready {k S} [DecidableEq S] (q : S) (w : Word) (p : ℕ) (b : Bool) : Local (Track k S) :=
  ⟨initialMem q (inputTape w p),[],b⟩

private def start {k S} [DecidableEq S] (q : S) : Update (Track k S) :=
  ⟨fun | .input j => ⟨some (decide (j = .left)),some .right⟩
       | .work _ .origin => ⟨some true,none⟩
       | .state j => ⟨some (decide (q = j)),none⟩
       | _ => {},true⟩

private theorem start_correct {k S} [DecidableEq S] (q : S) (buf : Word) (b : Bool) :
    (start (k := k) q).apply ⟨fun _ ↦ blank,buf,b⟩ = loading q [] buf := by
  simp only [start,Update.apply,loading,Local.mk.injEq,and_self,and_true]
  funext l
  cases l with
  | input j =>
    cases j <;> apply tape_ext <;> first | rfl | (intro i; cases i <;> rfl)
  | work i j =>
    cases j <;> apply tape_ext <;> first | rfl | (intro i; cases i <;>
      simp [after_cell,start,initialMem,workTape,workCell,flagTape,tapeOffset,blank])
  | state j =>
    apply tape_ext
    · rfl
    · intro i
      by_cases hi : i = 0 <;> simp [after_cell,start,initialMem,flagTape,blank,hi]

private def putInput {k S} (b : Option Bool) : Update (Track k S) :=
  ⟨fun | .input j => match b with
        | some v => ⟨if j = .data then some v else none,some .right⟩
        | none => ⟨if j = .right then some true else none,none⟩
       | _ => {}, b.isSome⟩

private theorem snoc_input (w : Word) (b : Bool) (i : ℕ) :
    inputBit (w++[b]) i = if i = w.length+1 then b else inputBit w i := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : i < w.length
    · simp [inputBit,List.getElem?_append,h,Nat.ne_of_lt h]
    · rcases eq_or_ne i w.length with rfl | hn
      · simp [inputBit,List.getElem?_append]
      · have he : w.length < i := by omega
        simp [inputBit,List.getElem?_eq_none (by simp; omega : (w++[b]).length ≤ i),
          List.getElem?_eq_none (by omega : w.length ≤ i),hn]

private theorem load_some {k S} [DecidableEq S] (q : S) (w buf : Word) (b : Bool) :
    (putInput (k := k) (some b)).apply {(loading q w (b::buf)) with buf := buf} =
      loading q (w++[b]) buf := by
  simp only [Update.apply,loading,Local.mk.injEq,putInput,Option.isSome_some,and_self,and_true]
  funext l
  cases l with
  | input j =>
    apply tape_ext
    · cases j <;> simp [after_pos,putInput,initialMem,loadInput,moved]
    · intro i
      cases j <;> simp [after_cell,putInput,initialMem,loadInput,snoc_input]
  | work | state => rfl

private theorem load_none {k S} [DecidableEq S] (q : S) (w : Word) :
    (putInput (k := k) none).apply (loading q w []) = ready q w (w.length+1) false := by
  simp only [Update.apply,loading,ready,Local.mk.injEq,putInput,Option.isSome_none,and_self,and_true]
  funext l
  cases l with
  | input j =>
    apply tape_ext
    · cases j <;> rfl
    · intro i
      cases j <;> simp [after_cell,putInput,initialMem,loadInput,inputTape,inputCells]
  | work | state => rfl

private def loadRound {k S} (x : Local (Track k S)) :=
  (putInput x.buf.head?).apply {x with buf := x.buf.tail}

private theorem load_code {k S} [Fintype S] [DecidableEq S] : Fixed (loadRound (k := k) (S := S)) := by
  let someCode := chooseBranch (act (putInput (k := k) (S := S) (some true))) (act (putInput (some false)))
  convert compose pending (chooseBranch (compose pop someCode) (act (putInput none))) using 1
  funext x
  cases h : x.buf with
  | nil => simp [loadRound,h,Function.comp_def,Update.apply]
  | cons b bs => cases b <;> simp [loadRound,h,Function.comp_def,Update.apply]

private abbrev Performs {L : Type} [Fintype L] (f : Local L → Local L) (p : Program) (n : ℕ) :=
  ∀ s x, Tape.Run p (render s x) (render s (f x)) n 0

private theorem load_loop {k S} [Fintype S] [DecidableEq S] {p n}
    (run : Performs (loadRound (k := k) (S := S)) p n) (root : Store) (q : S) (w buf : Word) :
    Tape.Run (.loop p) (render root (loading (k := k) q w buf))
      (render root (ready (k := k) q (w++buf) ((w++buf).length+1) false)) ((n+1)*(buf.length+1)+1) 0 := by
  induction buf generalizing w with
  | nil =>
    rw [List.append_nil]
    have h := run root (loading q w [])
    change Tape.Run _ _ (render _ ((putInput none).apply (loading q w []))) _ _ at h
    rw [load_none] at h
    simpa [Nat.add_comm] using Tape.iter (by rfl) h (Tape.stop _ _ rfl)
  | cons b bs ih =>
    have h := run root (loading q w (b::bs))
    change Tape.Run _ _ (render _ ((putInput (some b)).apply {(loading (k := k) q w (b::bs)) with buf := bs})) _ _ at h
    rw [load_some] at h
    have hloop := Tape.iter rfl h (ih (w++[b]))
    simpa [List.append_assoc,Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hloop

private def rewind {k S} (b : Track k S → Bool) : Update (Track k S) :=
  let left := b (.input .left)
  ⟨fun | .input _ => ⟨none,some (if left then .right else .left)⟩ | _ => {}, !left⟩

private theorem rewind_code {k S} [Fintype S] [DecidableEq S] :
    Fixed (fun x : Local (Track k S) ↦ (rewind (seen x)).apply x) :=
  dispatch (fun b x ↦ (rewind b).apply x) (fun _ ↦ act _) (fun _ _ _ ↦ rfl)

private theorem rewind_correct {k S} [DecidableEq S] (q : S) (w : Word) (p : ℕ) :
    (rewind (seen (ready (k := k) q w p true))).apply (ready q w p true) =
      ready q w (if p=0 then 1 else p-1) (decide (p≠0)) := by
  simp only [rewind,seen,ready,initialMem,inputTape,RationalTape.Tape.read,inputCells,Update.apply,Local.mk.injEq,and_true]
  constructor
  · funext l
    cases l with
    | input i => cases p <;> simp [Action.apply,RationalTape.Tape.move,initialMem,inputTape,inputCells]
    | work | state => rfl
  · simp

private theorem rewind_loop {k S} [Fintype S] [DecidableEq S] {p n}
    (run : Performs (fun x : Local (Track k S) ↦ (rewind (seen x)).apply x) p n)
    (root : Store) (q : S) (w : Word) (i : ℕ) :
    Tape.Run (.loop p) (render root (ready (k := k) q w i true)) (render root (ready (k := k) q w 1 false))
      ((n+1)*(i+1)+1) 0 := by
  induction i with
  | zero =>
    have h := run root (ready q w 0 true)
    dsimp only at h
    rw [rewind_correct] at h
    simpa [Nat.add_comm] using Tape.iter (by rfl) h (Tape.stop _ _ rfl)
  | succ i ih =>
    have h := run root (ready q w (i+1) true)
    dsimp only at h
    rw [rewind_correct] at h
    simpa [Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using Tape.iter (by rfl) h ih

private theorem machine_loop {k S} [Fintype S] [DecidableEq S] (tm : Turing.MultiTapeTM k Bool S)
    {p n} (run : Performs (fun x ↦ advance (action tm (seen x)) x) p n) (root : Store)
    {w : Word} (c : Turing.Cfg k Bool S w) (steps : ℕ) (halt : (tm.runFrom c steps).state = none) :
    Tape.Run (.loop p) (render root (snapshot c)) (render root (snapshot (tm.runFrom c steps)))
      ((n+1)*steps+1) 0 := by
  cases h : c.state with
  | none =>
    rw [tm.runFrom_eq_of_halt c (Nat.zero_le _) h]
    exact (Tape.stop _ _ (by simp [render,snapshot,h])).mono (by omega) le_rfl
  | some q =>
    cases steps with
    | zero => change c.state = none at halt; simp_all
    | succ j =>
      have hs := run root (snapshot c)
      dsimp only at hs
      rw [step_correct tm c h] at hs
      have he : tm.runFrom c (j+1) = tm.runFrom (tm.step c) j := Function.iterate_succ_apply _ _ _
      rw [he] at halt ⊢
      exact (Tape.iter (by simp [render,snapshot,h]) hs
        (machine_loop tm run root (tm.step c) j halt)).mono (by simp [Nat.mul_succ]; omega) le_rfl
termination_by steps

end BitCompiler

namespace IO

open IntegerTape
open Turing.MultiTapeTM (frame encPair encBits encUnary)
open Tape (Run op)

private def prefixWord (v : ℕ → Word) (n : ℕ) := (List.range n).flatMap v

@[simp] private theorem prefix_zero (v : ℕ → Word) : prefixWord v 0 = [] := rfl
@[simp] private theorem prefix_succ (v : ℕ → Word) (n : ℕ) :
    prefixWord v (n+1) = prefixWord v n ++ v n := by simp [prefixWord,List.range_succ]

private def maskBit (s : Store) (j : ℕ) := decide ((s.rat 2).read < (s.rat 1).cell j)
private def dataBits (s : Store) (i : ℕ) : Word :=
  [decide ((s.rat 0).cell i < (s.rat 2).read),decide ((s.rat 2).read < (s.rat 0).cell i)]

private def rowWord (s : Store) (m i : ℕ) := prefixWord (fun j ↦ dataBits s (i*m+j)) m
private def tableWord (s : Store) (r m : ℕ) := prefixWord (rowWord s m) r

open Turing.MultiTapeTM

abbrev Packet := ℕ × ℕ × Word × Word

def packet (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) : Packet :=
  let s := input A X
  (r,m,(List.range m).map (maskBit s),tableWord s r m)

private theorem prefix_length (v : ℕ → Word) (n l : ℕ) (h : ∀ i < n, (v i).length = l) :
    (prefixWord v n).length = n*l := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [ih (fun i hi ↦ h i (by omega)),h n (by omega),Nat.add_mul]

end IO

namespace Algorithm

open Turing.MultiTapeTM
open ComputableTidilyInPolyTime

/-- Internal lists always use framed elements, including lists of Booleans.
Natural numbers in the control state use unary encoding. -/
private class Wire (α : Type) where
  enc : α ↪ List Bool

private instance : Wire ℕ := ⟨encUnary⟩
private instance : Wire Bool := ⟨encBool⟩
private instance {α β} [Wire α] [Wire β] : Wire (α × β) := ⟨encPair Wire.enc Wire.enc⟩
private instance {α} [Wire α] : Wire (List α) := ⟨encList Wire.enc⟩

@[fun_prop] private def Fast {α β : Type} [Wire α] [Wire β] (f : α → β) : Prop :=
  ComputableTidilyInPolyTime f Wire.enc Wire.enc

section Constructors
variable {α β γ : Type} [Wire α] [Wire β] [Wire γ]

@[fun_prop] private theorem fast_id : Fast (fun x : α ↦ x) := id'
@[fun_prop] private theorem fast_const (v : β) : Fast (fun _ : α ↦ v) := const v
@[fun_prop] private theorem fast_comp {f : β → γ} {g : α → β} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ f (g x)) := ComputableTidilyInPolyTime.comp hf hg
@[fun_prop] private theorem fast_pair {f : γ → α} {g : γ → β} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ (f x,g x)) := ComputableTidilyInPolyTime.prod hf hg
@[fun_prop] private theorem fast_fst : Fast (Prod.fst : α × β → α) := fst _ _
@[fun_prop] private theorem fast_snd : Fast (Prod.snd : α × β → β) := snd _ _
@[fun_prop] private theorem fast_ite {b : α → Prop} [∀ x,Decidable (b x)] {f g : α → β}
    (hb : Fast (fun x ↦ decide (b x))) (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ if b x then f x else g x) := ite_decide hb hf hg
@[fun_prop] private theorem fast_eq [DecidableEq β] {f g : α → β} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ decide (f x = g x)) := decide_eq' hf hg
@[fun_prop] private theorem fast_ne [DecidableEq β] {f g : α → β} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ decide (f x ≠ g x)) := ComputableTidilyInPolyTime.decide_ne hf hg
@[fun_prop] private theorem fast_le {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ decide (f x ≤ g x)) := unary_le' hf hg
@[fun_prop] private theorem fast_lt {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ decide (f x < g x)) := unary_lt' hf hg
@[fun_prop] private theorem fast_add {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ f x + g x) := unary_add.comp (hf.prod hg)
@[fun_prop] private theorem fast_sub {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ f x - g x) := unary_sub.comp (hf.prod hg)
@[fun_prop] private theorem fast_mul {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ f x * g x) := unary_mul.comp (hf.prod hg)
@[fun_prop] private theorem fast_min {f g : α → ℕ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ min (f x) (g x)) := unary_min.comp (hf.prod hg)
@[fun_prop] private theorem fast_not : Fast Bool.not := bool_not
@[fun_prop] private theorem fast_and {f g : α → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ f x && g x) := bool_and' hf hg
@[fun_prop] private theorem fast_or {f g : α → Bool} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ f x || g x) := bool_or.comp (hf.prod hg)
@[fun_prop] private theorem fast_range : Fast List.range := range
@[fun_prop] private theorem fast_map {f : α → β → γ} {l : α → List β} (hl : Fast l)
    (hf : Fast (fun q : α × β ↦ f q.1 q.2)) : Fast (fun x ↦ (l x).map (f x)) := mapWithInput hl hf
@[fun_prop] private theorem fast_flatMap {f : α → β → List γ} {l : α → List β} (hl : Fast l)
    (hf : Fast (fun q : α × β ↦ f q.1 q.2)) : Fast (fun x ↦ (l x).flatMap (f x)) := flatMapWithInput hl hf
@[fun_prop] private theorem fast_filter {f : α → β → Bool} {l : α → List β} (hl : Fast l)
    (hf : Fast (fun q : α × β ↦ f q.1 q.2)) : Fast (fun x ↦ (l x).filter (f x)) := filterWithInput hl hf
@[fun_prop] private theorem fast_append {f g : α → List β} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ f x ++ g x) := listAppend' hf hg
@[fun_prop] private theorem fast_cons {f : α → β} {g : α → List β} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ f x :: g x) := cons' hf hg
@[fun_prop] private theorem fast_get {l : α → List β} {i : α → ℕ} (d : β) (hl : Fast l) (hi : Fast i) :
    Fast (fun x ↦ (l x).getD (i x) d) :=
  (listGetD (encA := Wire.enc) (encL := encList Wire.enc) d).comp (hl.prod hi)
@[fun_prop] private theorem fast_length : Fast (List.length (α := β)) := length_list _
@[fun_prop] private theorem fast_replicate {f : α → ℕ} {g : α → β} (hf : Fast f) (hg : Fast g) :
    Fast (fun x ↦ List.replicate (f x) (g x)) := replicate hf hg

end Constructors

private abbrev Cell := Bool × Bool
private abbrev Grid := List (List Cell)
private abbrev State := List ℕ × Grid
private abbrev Packet := IO.Packet
private def R (x : Packet) := x.1
private def M (x : Packet) := x.2.1
private def shore (x : Packet) (j : ℕ) := x.2.2.1.getD j false
private def val (s : Cell) : ℤ := if s.1 then -1 else if s.2 then 1 else 0
private def pack (z : ℤ) : Cell := (decide (z<0),decide (0<z))
private def grid (r m : ℕ) (f : ℕ → ℕ → Cell) : Grid :=
  (List.range r).map (fun i ↦ (List.range m).map (f i))
private def cell (g : Grid) (i j : ℕ) : Cell := (g.getD i []).getD j (false,false)
private def readCell (x : Packet) (i j : ℕ) : Cell :=
  let k := 2 * (i*M x+j)
  (x.2.2.2.getD k false,x.2.2.2.getD (k+1) false)
private def init (x : Packet) : State := (List.replicate (R x) 0,grid (R x) (M x) (readCell x))

private def firstIndex (l : List ℕ) (d : ℕ) (test : ℕ → Bool) :=
  ((l.filter test) ++ [d]).headD 0

private def nonzero (x : Cell) := decide (val x ≠ 0)
private def candidate (x : Packet) (t : State) (j : ℕ) :=
  firstIndex (List.range (R x)) (R x) (fun i ↦ decide (t.1.getD i 0 = 0) && nonzero (cell t.2 i j))

private def pivotCell (atPivot : Bool) (s a b c : Cell) : Cell :=
  pack (if atPivot then val s * val b else val a - val c * val s * val b)

private def stepTable (x : Packet) (t : State) (j k : ℕ) : State :=
  let labels := (List.range (R x)).map fun i ↦ if i=k then min (j+1) (M x) else min (t.1.getD i 0) (M x)
  let g := grid (R x) (M x) fun i l ↦ pivotCell (decide (i=k)) (cell t.2 k j)
    (cell t.2 i l) (cell t.2 k l) (cell t.2 i j)
  (labels,g)

private def step (x : Packet) (t : State) (j : ℕ) :=
  let k := candidate x t j
  if k < R x then stepTable x t j k else t

private def shoreCols (x : Packet) (b : Bool) :=
  (List.range (M x)).filter fun j ↦ decide (shore x j = b)
private def bothCols (x : Packet) := shoreCols x true ++ shoreCols x false
private def normalized (x : Packet) := (bothCols x).foldl (step x) (init x)

private theorem finite_fast {α β : Type} [Wire α] [Wire β] [Finite α] (f : α → β) : Fast f :=
  ComputableTidilyInPolyTime.of_finite _

@[fun_prop] private theorem fast_grid {α : Type} [Wire α] {r m : α → ℕ} {f : α → ℕ → ℕ → Cell}
    (hr : Fast r) (hm : Fast m) (hf : Fast (fun p : (α × ℕ) × ℕ ↦ f p.1.1 p.1.2 p.2)) :
    Fast (fun x ↦ grid (r x) (m x) (f x)) := by
  unfold grid
  apply fast_map (fast_comp fast_range hr)
  apply fast_map (fast_comp fast_range (fast_comp hm fast_fst))
  exact hf

@[fun_prop] private theorem fast_cell {α : Type} [Wire α] {g : α → Grid} {i j : α → ℕ}
    (hg : Fast g) (hi : Fast i) (hj : Fast j) : Fast (fun x ↦ cell (g x) (i x) (j x)) := by
  unfold cell; fun_prop

@[fun_prop] private theorem fast_first {α : Type} [Wire α] {l : α → List ℕ} {d : α → ℕ} {f : α → ℕ → Bool}
    (hl : Fast l) (hd : Fast d) (hf : Fast (fun p : α × ℕ ↦ f p.1 p.2)) :
    Fast (fun x ↦ firstIndex (l x) (d x) (f x)) := by
  unfold firstIndex
  exact (listHeadDWithInput (encA := encUnary) 0 (show Fast _ by fun_prop))

@[fun_prop] private theorem fast_nonzero : Fast nonzero := finite_fast _
@[fun_prop] private theorem fast_pivotCell {α : Type} [Wire α] {b : α → Bool} {s c₀ c₁ c₂ : α → Cell}
    (hb : Fast b) (hs : Fast s) (h₀ : Fast c₀) (h₁ : Fast c₁) (h₂ : Fast c₂) :
    Fast (fun x ↦ pivotCell (b x) (s x) (c₀ x) (c₁ x) (c₂ x)) :=
  fast_comp (g := fun x ↦ (b x,s x,c₀ x,c₁ x,c₂ x)) (finite_fast (fun p : Bool × Cell × Cell × Cell × Cell ↦ pivotCell p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (fast_pair hb (fast_pair hs (fast_pair h₀ (fast_pair h₁ h₂))))

private theorem fast_init : Fast init := by unfold init readCell R M; fun_prop
private theorem fast_step : Fast (fun p : (Packet × State) × ℕ ↦ step p.1.1 p.1.2 p.2) := by
  unfold step candidate stepTable R M
  fun_prop
private theorem fast_both : Fast bothCols := by unfold bothCols shoreCols M shore; fun_prop

private theorem enc_list_bound {α : Type} (e : α ↪ List Bool) (l : List α) (b : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ b) : (encList e l).length ≤ l.length*(2*b+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun a ha ↦ h a (.tail _ ha))
    simp only [encList_cons,List.length_append,length_frame,List.length_cons,Nat.add_mul]
    omega

private theorem state_growth (x : Packet) (t : State) (j k : ℕ) :
    (Wire.enc (stepTable x t j k)).length ≤ (R x+1)*(100*(M x+1)) := by
  let u := stepTable x t j k
  have hn := enc_list_bound encUnary u.1 (M x) (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    simp only [encUnary_apply,List.length_replicate]
    split <;> exact min_le_right ..)
  have hcell (v : Cell) : ((Wire.enc : Cell ↪ _) v).length ≤ 4 := by
    obtain ⟨a,b⟩ := v
    cases a <;> cases b <;> decide
  have hg := enc_list_bound (encList (Wire.enc (α := Cell))) u.2 (M x*9) (by
    intro row hrow
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hrow
    simpa using enc_list_bound (Wire.enc (α := Cell)) ((List.range (M x)).map _) 4 (fun a _ ↦ hcell a))
  change (encPair (encList encUnary) (encList (encList (Wire.enc (α := Cell)))) u).length ≤ _
  rw [length_encPair]
  have he : u.1.length = R x ∧ u.2.length = R x := by simp [u,stepTable,grid]
  rw [he.1] at hn
  rw [he.2] at hg
  nlinarith

private theorem fast_normalized : Fast normalized := by
  apply foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (id' : Fast (fun x : Packet ↦ x)) fast_both fast_init fast_step
    (growth := fun x ↦ (R x+1)*(100*(M x+1)))
  · exact polyBounded (show Fast (fun x : Packet ↦ (R x+1)*(100*(M x+1))) by unfold R M; fun_prop)
  · intro x t j _
    dsimp only [step]
    split
    · exact (state_growth ..).trans (Nat.le_add_left ..)
    · exact Nat.le_add_right ..

private theorem get_map_range {α} (n : ℕ) (f : ℕ → α) (i : ℕ) (hi : i<n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa : i < ((List.range n).map f).length)]

private theorem grid_at {r m : ℕ} (f : ℕ → ℕ → Cell) (i : Fin r) (j : Fin m) :
    cell (grid r m f) i j = f i j := by
  simp [grid,cell,get_map_range,i.isLt,j.isLt]

private theorem first_spec (l : List ℕ) (d : ℕ) (t : ℕ → Bool) :
    (firstIndex l d t ∈ l ∧ t (firstIndex l d t) = true) ∨
    (firstIndex l d t = d ∧ ∀ i ∈ l, t i = false) := by
  cases h : l.filter t with
  | nil =>
    right
    refine ⟨by simp [firstIndex,h],?_⟩
    intro i hi
    cases hu : t i with
    | false => rfl
    | true =>
      have hg := List.mem_filter.mpr ⟨hi,hu⟩
      rw [h] at hg
      contradiction
  | cons a as =>
    have ha : a ∈ l.filter t := h ▸ List.mem_cons_self
    simpa [firstIndex,h] using Or.inl (b := firstIndex l d t = d ∧ ∀ i ∈ l, t i = false) (List.mem_filter.mp ha)

private def table (t : State) : Matrix (Fin r) (Fin m) ℤ := fun i j ↦ val (cell t.2 i j)
private def key (t : State) (i : Fin r) := t.1.getD i 0

private theorem val_pack {z : ℤ} (hz : Polyhedra.Ternary z) : val (pack z) = z := by
  rcases hz with h | h | h <;> subst z <;> decide

private theorem ternary_of_tu {I J : Type} {Q : Matrix I J ℤ} (hQ : Q.IsTotallyUnimodular) (i j) :
    Polyhedra.Ternary (Q i j) := by
  obtain ⟨s,hs⟩ := hQ.apply i j
  rw [← hs]
  cases s <;> simp [Polyhedra.Ternary]

private def pivoted (Q : Matrix (Fin r) (Fin m) ℤ) (k : Fin r) (j : Fin m) :
    Matrix (Fin r) (Fin m) ℤ := fun i l ↦
  if i = k then Q k j * Q k l else Q i l - Q i j * Q k j * Q k l

private theorem pivot_certificate (Q : Matrix (Fin r) (Fin m) ℤ) (k : Fin r) (j : Fin m)
    (hQ : Q.IsTotallyUnimodular) (hn : Q k j ≠ 0) :
    ∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P ∧ pivoted Q k j = P * Q ∧
      (pivoted Q k j).IsTotallyUnimodular := by
  classical
  let B := (1 : Matrix (Fin r) (Fin r) ℤ).updateCol k (Q.col j)
  have hdet : B.det = Q k j := by
    change ((1 : Matrix (Fin r) (Fin r) ℤ).updateCol k (Q.col j)).det = _
    rw [← Matrix.cramer_apply,Matrix.cramer_one]
    rfl
  have hunit : IsUnit B.det := hdet ▸ tu_entry_unit hQ hn
  have hs : Q k j * Q k j = 1 := by
    rcases Int.isUnit_iff.mp (hdet ▸ hunit : IsUnit (Q k j)) with h | h <;> simp [h]
  have hmul : B * pivoted Q k j = Q := by
    ext i l
    let D := pivoted Q k j
    change (∑ a, B i a * D a l) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have he : ∑ a ∈ Finset.univ.erase k, B i a * D a l =
        ∑ a ∈ Finset.univ.erase k, if a=i then D a l else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [B,Matrix.updateCol_ne (Finset.ne_of_mem_erase ha),Matrix.one_apply,eq_comm]
    rw [he,Finset.sum_ite_eq']
    by_cases h : i=k
    · subst i
      simp [B,D,pivoted,← mul_assoc,hs]
    · simp [B,D,pivoted,h,sub_eq_add_neg]
      ring
  have heq : pivoted Q k j = B⁻¹ * Q := by
    exact (B.nonsing_inv_mul_cancel_left _ hunit).symm.trans (congrArg (B⁻¹ * ·) hmul)
  let source := (1 : Matrix (Fin r) (Fin r) ℤ).fromCols Q
  let pick : Fin r ⊕ Fin m → Fin r ⊕ Fin m := Sum.elim (fun i ↦ if i=k then .inr j else .inl i) Sum.inr
  have he : B.fromCols Q = source.submatrix id pick := by
    ext a (i | l)
    · by_cases h : i=k <;> simp [source,pick,B,fromCols,Matrix.updateCol_apply,h]
    · rfl
  exact ⟨B⁻¹,(isUnit_iff_isUnit_det _).mpr (B.isUnit_nonsing_inv_det hunit),heq,
    heq ▸ Polyhedra.tu_basis_coordinates B Q (he ▸ hQ.one_fromCols.submatrix _ _) hunit⟩

private theorem flat_at (v : ℕ → List Bool) (n l : ℕ) (h : ∀ i < n, (v i).length = l)
    (i j : ℕ) (hi : i<n) (hj : j<l) (d : Bool) :
    (IO.prefixWord v n).getD (i*l+j) d = (v i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [IO.prefix_succ]
    have hl := IO.prefix_length v n l (fun a ha ↦ h a (by omega))
    by_cases he : i=n
    · subst i
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega),hl,Nat.add_sub_cancel_left]
    · have hi' : i<n := by omega
      have hb := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hi')
      have hz : i*l+j < n*l := by rw [Nat.succ_mul] at hb; omega
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega),← List.getD_eq_getElem?_getD]
      exact ih (fun a ha ↦ h a (by omega)) hi'

private theorem source_entry (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) (i : Fin r) (j : Fin m) :
    ((input A X).rat 0).cell (i.val*m+j.val) = (A i j : ℚ) := by
  let Q := A.map (fun z ↦ (z : ℚ))
  have he : RationalSolve.rowMajor Q = List.ofFn (fun t : Fin (r*m) ↦ Q t.divNat t.modNat) := by
    rw [List.ofFn_mul]
    unfold RationalSolve.rowMajor
    congr 1
    apply congrArg List.ofFn
    funext a
    apply congrArg List.ofFn
    funext b
    have eq (h) : (⟨a.val*m+b.val,h⟩ : Fin (r*m)) = Fin.mkDivMod a b :=
      Fin.ext (by simp [Fin.mkDivMod,Nat.mul_comm])
    simp only [eq,Fin.divNat_mkDivMod,Fin.modNat_mkDivMod]
  change (RationalSolve.rowMajor Q)[i.val*m+j.val]?.getD 0 = Q i j
  rw [he]
  have h := (Fin.mkDivMod i j).isLt
  change m*i.val+j.val < r*m at h
  rw [Nat.mul_comm i.val m]
  simp only [List.getElem?_eq_getElem (by simpa using h :
    m*i.val+j.val < (List.ofFn fun t : Fin (r*m) ↦ Q t.divNat t.modNat).length),Option.getD_some,List.getElem_ofFn]
  exact congrArg₂ Q (Fin.divNat_mkDivMod i j) (Fin.modNat_mkDivMod i j)

private theorem packet_mask (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) (j : Fin m) :
    shore (IO.packet A X) j = decide (j ∈ X) := by
  unfold shore IO.packet
  rw [get_map_range _ _ _ j.isLt]
  change decide (0 < (List.ofFn (fun e : Fin m ↦ if e ∈ X then (1 : ℚ) else 0))[j.val]?.getD 0) = _
  simp [List.getElem?_eq_getElem (by simpa using j.isLt : j.val <
    (List.ofFn (fun e : Fin m ↦ if e ∈ X then (1 : ℚ) else 0)).length)]
  split <;> simp_all

private theorem packet_cell (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) (i : Fin r) (j : Fin m) :
    readCell (IO.packet A X) i j = pack (A i j) := by
  let s := input A X
  have hrow (i : ℕ) : (IO.rowWord s m i).length = m*2 :=
    IO.prefix_length _ _ _ (fun _ _ ↦ rfl)
  have hbit (b : ℕ) (hb : b < 2) : (IO.tableWord s r m).getD (2*(i.val*m+j.val)+b) false =
      (IO.dataBits s (i.val*m+j.val)).getD b false := by
    have h₀ : 2*(i.val*m+j.val)+b = i.val*(m*2)+(j.val*2+b) := by ring
    rw [h₀]
    have hm := Nat.mul_le_mul_right 2 (Nat.succ_le_of_lt j.isLt)
    have hr := flat_at _ r (m*2) (fun i _ ↦ hrow i) i.val (j.val*2+b) i.isLt (by omega) false
    exact hr.trans (flat_at _ m 2 (fun _ _ ↦ rfl) j.val b j.isLt hb false)
  apply Prod.ext
  · change (IO.tableWord s r m).getD (2*(i.val*m+j.val)+0) false = _
    rw [hbit 0 (by decide)]
    change decide (((input A X).rat 0).cell _ < (0 : ℚ)) = decide (A i j < 0)
    rw [source_entry]
    simp
  · change (IO.tableWord s r m).getD (2*(i.val*m+j.val)+1) false = _
    rw [hbit 1 (by decide)]
    change decide ((0 : ℚ) < ((input A X).rat 0).cell _) = decide (0 < A i j)
    rw [source_entry]
    simp

private theorem packet_cols (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) (b : Bool) (j : ℕ) :
    j ∈ shoreCols (IO.packet A X) b ↔ ∃ c : Fin m, c.val=j ∧ decide (c∈X) = b := by
  simp only [shoreCols,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hj,he⟩
    exact ⟨⟨j,hj⟩,rfl,(packet_mask A X ⟨j,hj⟩).symm.trans he⟩
  · rintro ⟨c,rfl,he⟩
    exact ⟨c.isLt,(packet_mask A X c).trans he⟩

private theorem step_at (x : Packet) (t : State) (k : Fin (R x)) (j : Fin (M x))
    (ht : (table t : Matrix (Fin (R x)) (Fin (M x)) ℤ).IsTotallyUnimodular)
    (hn : table t k j ≠ 0) :
    (table (stepTable x t j k) : Matrix (Fin (R x)) (Fin (M x)) ℤ) = pivoted (table t) k j := by
  obtain ⟨_,_,_,ht'⟩ := pivot_certificate (table t) k j ht hn
  ext i l
  change val (cell (grid _ _ _) i l) = _
  rw [grid_at]
  change val (pack _) = _
  convert val_pack (ternary_of_tu ht' i l) using 2
  simp [pivoted,table,Fin.ext_iff]

private structure Good (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m))
    (t : State) (seen : List ℕ) : Prop where
  transform : ∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P ∧ table t = P * A
  tu : (table t : Matrix (Fin r) (Fin m) ℤ).IsTotallyUnimodular
  labels : ∀ i : Fin r, key t i = 0 ∨ ∃ c : Fin m, c.val ∈ seen ∧ key t i = c.val+1 ∧
    ∀ a : Fin r, table t a c = if a=i then 1 else 0
  free_zero : ∀ i : Fin r, key t i = 0 → ∀ c : Fin m, c.val ∈ seen → table t i c = 0
  lower_zero : ∀ i : Fin r, (∀ j : Fin m, key t i = j.val+1 → j ∉ X) →
    ∀ c : Fin m, c.val ∈ seen → c ∈ X → table t i c = 0

private theorem good_init (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) (hA : FullRowRankTU A) :
    Good A X (init (IO.packet A X)) [] := by
  have ht : table (init (IO.packet A X)) = A := by
    ext i j
    change val (cell (grid r m _) i j) = A i j
    rw [grid_at,packet_cell]
    exact val_pack (ternary_of_tu hA.1 i j)
  refine ⟨⟨1,isUnit_one,ht.trans (Matrix.one_mul A).symm⟩,by rw [ht]; exact hA.1,?_,?_,?_⟩
  · intro i
    left
    simp [key,init,List.getD_eq_getElem?_getD,i.isLt,R,IO.packet]
  · simp
  · simp

private theorem good_skip {A : Matrix (Fin r) (Fin m) ℤ} {X : Finset (Fin m)}
    {t : State} {seen : List ℕ} (h : Good A X t seen) (j : Fin m)
    (order : j∈X → ∀ c : Fin m, c.val∈seen → c∈X)
    (hz : ∀ i : Fin r, key t i = 0 → table t i j = 0) : Good A X t (seen++[j.val]) := by
  refine ⟨h.transform,h.tu,?_,?_,?_⟩
  · intro i
    rcases h.labels i with hf | ⟨c,hc,hkey,hcol⟩
    · exact Or.inl hf
    · exact Or.inr ⟨c,List.mem_append_left _ hc,hkey,hcol⟩
  · intro i hi c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h.free_zero i hi c hc
    · have ee : c = j := Fin.ext (List.mem_singleton.mp hc)
      exact ee ▸ hz i hi
  · intro i hi c hc hx
    rcases List.mem_append.mp hc with hc | hc
    · exact h.lower_zero i hi c hc hx
    · have ee : c = j := Fin.ext (List.mem_singleton.mp hc)
      subst c
      rcases h.labels i with hf | ⟨l,hl,hk,_⟩
      · exact hz i hf
      · exact (hi l hk (order hx l hl)).elim

private theorem good_pivot {A : Matrix (Fin r) (Fin m) ℤ} {X : Finset (Fin m)}
    {t : State} {seen : List ℕ} (h : Good A X t seen) (k : Fin r) (j : Fin m)
    (hk : key t k = 0) (hn : table t k j ≠ 0) :
    Good A X (stepTable (IO.packet A X) t j k) (seen++[j.val]) := by
  let u := stepTable (IO.packet A X) t j k
  let Q : Matrix (Fin r) (Fin m) ℤ := table t
  have he : table u = pivoted Q k j := step_at (IO.packet A X) t k j h.tu hn
  obtain ⟨P,hP,htrans,htu⟩ := pivot_certificate Q k j h.tu hn
  have hkey (i : Fin r) : key u i = if i=k then j.val+1 else key t i := by
    change ((List.range r).map _).getD i 0 = _
    rw [get_map_range _ _ _ i.isLt]
    have hb : key t i ≤ m := by rcases h.labels i with hz | ⟨c,_,hc,_⟩; omega; have := c.isLt; omega
    change (if i.val=k.val then min (j.val+1) m else min (key t i) m) = _
    simp [Fin.ext_iff,min_eq_left hb,min_eq_left (Nat.succ_le_of_lt j.isLt)]
  have hs : Q k j * Q k j = 1 := by
    rcases Int.isUnit_iff.mp (tu_entry_unit h.tu hn) with hs | hs <;> change Q k j = _ at hs <;> simp [hs]
  have new_unit (i : Fin r) : table u i j = if i=k then 1 else 0 := by
    change (table u : Matrix (Fin r) (Fin m) ℤ) i j = _
    rw [he]
    by_cases hi : i=k
    · simpa [hi,pivoted] using hs
    · simp [pivoted,hi,mul_assoc,hs]
  have old_zero (i : Fin r) {l : Fin m} (hl : l.val ∈ seen) :
      table u i l = if i=k then 0 else Q i l := by
    have hz : Q k l = 0 := h.free_zero k hk l hl
    change (table u : Matrix (Fin r) (Fin m) ℤ) i l = _
    rw [he]
    simp [pivoted,hz]
  change Good A X u (seen++[j.val])
  obtain ⟨P₀,hP₀,h₀⟩ := h.transform
  refine ⟨⟨P*P₀,hP.mul hP₀,he.trans (htrans.trans (by rw [show Q = P₀*A from h₀,Matrix.mul_assoc]))⟩,
    he ▸ htu,?_,?_,?_⟩
  · intro i
    by_cases hi : i=k
    · subst i
      exact Or.inr ⟨j,by simp,by simp [hkey],new_unit⟩
    · rw [hkey,if_neg hi]
      rcases h.labels i with hfree | ⟨c,hc,hk',hu⟩
      · exact Or.inl hfree
      · refine Or.inr ⟨c,List.mem_append_left _ hc,hk',?_⟩
        intro a
        rw [old_zero a hc]
        by_cases ha : a=k
        · simp [ha,Ne.symm hi]
        · simp [ha,show Q a c = _ from hu a]
  · intro i hi c hc
    have hn' : i≠k := by rintro rfl; simp [hkey] at hi
    have hfree : key t i=0 := by simpa [hkey,hn'] using hi
    rcases List.mem_append.mp hc with hc | hc
    · simpa [old_zero i hc,hn'] using h.free_zero i hfree c hc
    · have ee : c=j := Fin.ext (List.mem_singleton.mp hc)
      simp [ee,new_unit,hn']
  · intro i hi c hc hx
    rcases List.mem_append.mp hc with hc | hc
    · rw [old_zero i hc]
      split
      · rfl
      · rename_i hn'
        apply h.lower_zero i (fun l hl ↦ hi l (by simpa [hkey,hn'] using hl)) c hc hx
    · have ee : c=j := Fin.ext (List.mem_singleton.mp hc)
      subst c
      have hn' : i≠k := by rintro rfl; exact hi j (by simp [hkey]) hx
      simp [new_unit,hn']

private theorem good_step {A : Matrix (Fin r) (Fin m) ℤ} {X : Finset (Fin m)}
    {t : State} {seen : List ℕ} (h : Good A X t seen) (j : Fin m)
    (order : j∈X → ∀ c : Fin m, c.val∈seen → c∈X) :
    Good A X (step (IO.packet A X) t j) (seen++[j.val]) := by
  let x := IO.packet A X
  let test := fun i ↦ decide (t.1.getD i 0 = 0) && nonzero (cell t.2 i j)
  have hfirst := first_spec (List.range r) r test
  let k := candidate x t j
  change (k ∈ List.range r ∧ test k = true) ∨ (k=r ∧ ∀ i ∈ List.range r, test i = false) at hfirst
  change Good A X (if k<r then stepTable x t j k else t) _
  rcases hfirst with ⟨hk,hyes⟩ | ⟨hk,hno⟩
  · have hlt := List.mem_range.mp hk
    rw [if_pos hlt]
    have hyes' : key t (⟨k,hlt⟩ : Fin r) = 0 ∧ table t (⟨k,hlt⟩ : Fin r) j ≠ 0 := by
      simpa [key,table,test,nonzero] using hyes
    exact good_pivot h ⟨k,hlt⟩ j hyes'.1 hyes'.2
  · rw [if_neg (by omega)]
    apply good_skip h j order
    intro i hi
    have := hno i (List.mem_range.mpr i.isLt)
    change (decide (key t i = 0) && decide (table t i j ≠ 0)) = false at this
    simpa [hi] using this

private theorem good_pass {A : Matrix (Fin r) (Fin m) ℤ} {X : Finset (Fin m)} (b : Bool)
    (todo : List ℕ) {t : State} {seen : List ℕ} (h : Good A X t seen)
    (hseen : b=true → ∀ c : Fin m, c.val∈seen → c∈X)
    (htodo : ∀ a ∈ todo, ∃ c : Fin m, c.val = a ∧ decide (c∈X)=b) :
    Good A X (todo.foldl (step (IO.packet A X)) t) (seen++todo) := by
  induction todo generalizing seen t with
  | nil => simpa using h
  | cons a as ih =>
    obtain ⟨j,rfl,hj⟩ := htodo a (by simp)
    have h' := good_step h j (fun hx ↦ hseen (by simpa [hx] using hj.symm))
    have h'' := ih h' (fun hb c hc ↦ by
      rcases List.mem_append.mp hc with hc | hc
      · exact hseen hb c hc
      · have ee : c=j := Fin.ext (List.mem_singleton.mp hc)
        exact ee ▸ of_decide_eq_true (hj.trans hb)) (fun a ha ↦ htodo a (.tail _ ha))
    simpa [List.append_assoc] using h''

private theorem good_normalized (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m)) (hA : FullRowRankTU A) :
    Good A X (normalized (IO.packet A X)) (bothCols (IO.packet A X)) := by
  let x := IO.packet A X
  have h₁ := good_pass true (shoreCols x true) (good_init A X hA) (by simp)
    (fun a ha ↦ (packet_cols A X true a).mp ha)
  rw [List.nil_append] at h₁
  have h₂ := good_pass false (shoreCols x false) h₁ (by simp) (fun a ha ↦ (packet_cols A X false a).mp ha)
  simpa [normalized,bothCols,List.foldl_append,x] using h₂

/-- A deterministic run of the two ordered pivot passes yields an admissible
shore basis. Every pivot table is again totally unimodular. -/
private noncomputable def effectiveTableau (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m))
    {M₀ : Matroid (Fin m)} (hA : FullRowRankTU A) (hM : RepresentsAll A M₀) : ShoreTableau A M₀ X := by
  classical
  let x := IO.packet A X
  let t := normalized x
  let Q : Matrix (Fin r) (Fin m) ℤ := table t
  let P := (good_normalized A X hA).transform.choose
  have hP := (good_normalized A X hA).transform.choose_spec.1
  have hQP : table t = P*A := (good_normalized A X hA).transform.choose_spec.2
  have rep : BinaryMatroids.Represents (Q.map (Int.castRingHom ℚ)) M₀ := by
    change BinaryMatroids.Represents ((table t : Matrix (Fin r) (Fin m) ℤ).map _) M₀
    rw [show table t = P*A from hQP]
    exact represents_mul P hP hM.2
  have hr : (Q.map (Int.castRingHom ℚ)).rank = r := by
    have hground := BinaryMatroids.rank_columns rep (Set.Subset.rfl (s := M₀.E))
    have hground' := BinaryMatroids.rank_columns hM.2 (Set.Subset.rfl (s := M₀.E))
    rw [hM.1,Set.image_univ,← rank_eq_finrank_span_cols] at hground hground'
    exact hground.symm.trans (hground'.trans hA.2)
  have full (j : Fin m) : j.val ∈ bothCols x := by
    by_cases hj : j∈X
    · exact List.mem_append_left _ ((packet_cols A X true _).mpr ⟨j,rfl,by simp [hj]⟩)
    · exact List.mem_append_right _ ((packet_cols A X false _).mpr ⟨j,rfl,by simp [hj]⟩)
  have choose (i : Fin r) : ∃ j : Fin m, key t i = j.val+1 ∧ ∀ a : Fin r, Q a j = if a=i then 1 else 0 := by
    rcases (good_normalized A X hA).labels i with hz | ⟨c,_,hc,he⟩
    · have surj := (Matrix.mulVec_surjective_iff_rank_eq_card (M := Q.map (Int.castRingHom ℚ))).mpr (by simpa using hr)
      obtain ⟨v,hv⟩ := surj (fun _ ↦ (1 : ℚ))
      have hh := congrFun hv i
      change ∑ a, (Q i a : ℚ)*v a = 1 at hh
      have ze (j : Fin m) : Q i j = 0 := (good_normalized A X hA).free_zero i hz j (full j)
      simp [ze] at hh
    · exact ⟨c,hc,he⟩
  let b (i : Fin r) : Fin m := ⟨key t i-1,by
    obtain ⟨j,hj,_⟩ := choose i
    rw [hj,Nat.add_sub_cancel]
    exact j.isLt⟩
  have hb (i) : key t i = (b i).val+1 := by
    obtain ⟨j,hj,_⟩ := choose i
    simp [b,hj]
  have hcol (i a : Fin r) : Q a (b i) = if a=i then 1 else 0 := by
    obtain ⟨j,hj,hj'⟩ := choose i
    have he : b i=j := Fin.ext (by simp [b,hj])
    exact he ▸ hj' a
  have hinj : Function.Injective b := by
    intro i j he
    by_contra hn
    have h₀ := hcol i i
    rw [he,hcol,if_neg hn] at h₀
    simp at h₀
  refine ⟨⟨b,hinj⟩,Q,?_,?_,(good_normalized A X hA).tu,rep,?_,?_⟩
  · ext i j
    exact (hcol j i).trans (Matrix.one_apply ..).symm
  · intro i hi j hj
    apply (good_normalized A X hA).lower_zero i _ j (full j) hj
    intro l hl
    change key t i = l.val+1 at hl
    have he : b i = l := Fin.ext (Nat.add_right_cancel ((hb i).symm.trans hl))
    exact he ▸ hi
  · change ∀ z, A *ᵥ z = 0 ↔ (table t : Matrix (Fin r) (Fin m) ℤ) *ᵥ z = 0
    rw [show table t = P*A from hQP]
    exact kernel_mul_unit hP A
  · change ∀ z, (A.map _) *ᵥ z = 0 ↔ ((table t : Matrix (Fin r) (Fin m) ℤ).map _) *ᵥ z = 0
    rw [show table t = P*A from hQP,Matrix.map_mul]
    exact kernel_mul_unit (hP.map (Int.castRingHom (ZMod 2)).mapMatrix) _

private def ord {n} (S : Finset (Fin n)) := S.orderIsoOfFin rfl
private def ids {n} (S : Finset (Fin n)) := List.ofFn (fun i : Fin S.card ↦ ((ord S i).val).val)

private theorem filter_ids {n : ℕ} (S : Finset (Fin n)) (f : ℕ → Bool)
    (h : ∀ i : Fin n, f i = decide (i∈S)) : (List.range n).filter f = ids S := by
  have hs : (ids S).SortedLT := by
    apply List.sortedLT_ofFn_iff.mpr
    intro a b hab
    exact (ord S).strictMono hab
  apply List.SortedLT.eq_of_mem_iff ((List.pairwise_lt_range (n := n)).sublist (List.filter_sublist ..)).sortedLT hs
  intro j
  simp only [List.mem_filter,List.mem_range,ids,List.mem_ofFn]
  constructor
  · rintro ⟨hj,hf⟩
    let i : Fin n := ⟨j,hj⟩
    have hh : i∈S := of_decide_eq_true ((h i).symm.trans hf)
    refine ⟨(ord S).symm ⟨i,hh⟩,?_⟩
    rw [OrderIso.apply_symm_apply]
  · rintro ⟨i,rfl⟩
    exact ⟨(ord S i).val.isLt,(h (ord S i).val).trans (decide_eq_true (ord S i).property)⟩

private def rowIds (x : Packet) (t : State) (b : Bool) : List ℕ :=
  (List.range (R x)).filter fun i ↦ decide (shore x (t.1.getD i 0 - 1) = b)

private def restrictGrid (g : Grid) (rows cols : List ℕ) : Grid :=
  rows.map (fun i ↦ cols.map (fun j ↦ cell g i j))

private abbrev Blocks := (ℕ × ℕ) × (ℕ × ℕ) × Grid × Grid × Grid
private abbrev top (y : Blocks) := y.1.1
private abbrev bot (y : Blocks) := y.1.2
private abbrev nx (y : Blocks) := y.2.1.1
private abbrev ny (y : Blocks) := y.2.1.2
private abbrev dgrid (y : Blocks) := y.2.2.1
private abbrev cgrid (y : Blocks) := y.2.2.2.1
private abbrev egrid (y : Blocks) := y.2.2.2.2

private def splitGrid (x : Packet) (t : State) : Blocks :=
  let H := rowIds x t true
  let K := rowIds x t false
  let xs := shoreCols x true
  let ys := shoreCols x false
  ((H.length,K.length),(xs.length,ys.length),restrictGrid t.2 H xs,restrictGrid t.2 H ys,restrictGrid t.2 K ys)
private def blocks (x : Packet) := splitGrid x (normalized x)

private theorem fast_blocks : Fast blocks := by
  have h : Fast (fun q : Packet × State ↦ splitGrid q.1 q.2) := by
    unfold splitGrid restrictGrid rowIds shoreCols shore R M
    fun_prop
  exact fast_comp (g := fun x ↦ (x,normalized x)) h (fast_pair fast_id fast_normalized)

private structure Describes {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    (y : Blocks) (B : CutBlocks A M₀ X) : Prop where
  top_eq : top y = B.topSize
  bot_eq : bot y = B.bottomSize
  nx_eq : nx y = X.card
  ny_eq : ny y = Xᶜ.card
  left : ∀ i : Fin B.topSize, ∀ j : Fin X.card, val (cell (dgrid y) i j) = B.D i (ord X j)
  mixed : ∀ i : Fin B.topSize, ∀ j : Fin Xᶜ.card, val (cell (cgrid y) i j) = B.C i (ord Xᶜ j)
  right : ∀ i : Fin B.bottomSize, ∀ j : Fin Xᶜ.card, val (cell (egrid y) i j) = B.E i (ord Xᶜ j)

private theorem restrict_at {n m} (S : Finset (Fin n)) (T : Finset (Fin m)) (g : Grid)
    (i : Fin S.card) (j : Fin T.card) :
    cell (restrictGrid g (ids S) (ids T)) i j = cell g (ord S i).val (ord T j).val := by
  simp [cell,restrictGrid,ids,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,i.isLt,j.isLt]

private theorem normalized_blocks {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    (hA : FullRowRankTU A) (hM : RepresentsAll A M₀) :
    Describes (blocks (IO.packet A X)) (blocksFromTableau hA hM (effectiveTableau A X hA hM)) := by
  let x := IO.packet A X
  let t := normalized x
  let T := effectiveTableau A X hA hM
  let H := topRows T
  have he (i : Fin r) : (T.basisLabel i).val = t.1.getD i 0-1 := rfl
  have h₁ : rowIds x t true = ids H := by
    apply filter_ids (n := r)
    intro i
    rw [← he i]
    simp [H,topRows,packet_mask,x]
  have h₂ : rowIds x t false = ids Hᶜ := by
    apply filter_ids (n := r)
    intro i
    rw [← he i]
    simp [H,topRows,packet_mask,x]
  have h₃ : shoreCols x true = ids X := by
    apply filter_ids (n := m)
    intro i
    simp [packet_mask,x]
  have h₄ : shoreCols x false = ids Xᶜ := by
    apply filter_ids (n := m)
    intro i
    simp [packet_mask,x]
  change Describes (splitGrid x t) (blocksFromTableau hA hM T)
  have len {n} (S : Finset (Fin n)) : (ids S).length = S.card := List.length_ofFn
  simp only [splitGrid,h₁,h₂,h₃,h₄,len] 
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · exact fun i j ↦ congrArg val (restrict_at H X t.2 i j)
  · exact fun i j ↦ congrArg val (restrict_at H Xᶜ t.2 i j)
  · exact fun i j ↦ congrArg val (restrict_at Hᶜ Xᶜ t.2 i j)

private def select {α : Type} [Inhabited α] (l : List α) (f : α → Bool) := (l.filter f).headD default
@[fun_prop] private theorem fast_select {α β : Type} [Wire α] [Wire β] [Inhabited β]
    {l : α → List β} {f : α → β → Bool} (hl : Fast l) (hf : Fast (fun q : α × β ↦ f q.1 q.2)) :
    Fast (fun x ↦ select (l x) (f x)) :=
  listHeadDWithInput (encA := Wire.enc) default (fast_filter hl hf)

private theorem select_good {α : Type} [Inhabited α] (l : List α) (f : α → Bool) (h : ∃ a ∈ l, f a=true) :
    select l f ∈ l ∧ f (select l f) = true := by
  obtain ⟨a,ha,ht⟩ := h
  have hs : a∈l.filter f := List.mem_filter.mpr ⟨ha,ht⟩
  cases he : l.filter f with
  | nil => rw [he] at hs; contradiction
  | cons b bs =>
    have hb : b∈l.filter f := he ▸ List.mem_cons_self
    simpa [select,he] using List.mem_filter.mp hb

private def pairs (r m : ℕ) := (List.range r).flatMap fun i ↦ (List.range m).map (fun j ↦ (i,j))
@[fun_prop] private theorem fast_pairs {α} [Wire α] {r m : α → ℕ} (hr : Fast r) (hm : Fast m) :
    Fast (fun x ↦ pairs (r x) (m x)) := by unfold pairs; fun_prop

private theorem mem_pairs {u : ℕ × ℕ} {r m : ℕ} : u ∈ pairs r m ↔ u.1 < r ∧ u.2 < m := by
  obtain ⟨a,b⟩ := u
  simp [pairs]

private def oneRef (y : Blocks) := select (pairs (top y) (ny y))
  (fun p ↦ nonzero (cell (cgrid y) p.1 p.2))

private theorem one_ref_good {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    {y : Blocks} {B : CutBlocks A M₀ X} (hy : Describes y B) (hc : BinaryMatroids.connectivity M₀ X = 1) :
    ∃ (i : Fin B.topSize) (j : Fin Xᶜ.card), oneRef y = (i.val,j.val) ∧ B.C i (ord Xᶜ j) ≠ 0 := by
  have hr := B.cutRank.trans hc
  obtain ⟨i,c,hn⟩ := exists_nonzero_entry B.C (by omega)
  let j := (ord Xᶜ).symm c
  have h₀ : (i.val,j.val) ∈ pairs (top y) (ny y) := mem_pairs.mpr ⟨by rw [hy.top_eq]; exact i.isLt,by rw [hy.ny_eq]; exact j.isLt⟩
  have h := select_good _ (fun p : ℕ × ℕ ↦ nonzero (cell (cgrid y) p.1 p.2)) ⟨_,h₀,show nonzero (cell (cgrid y) i j) = true from by
    simpa [nonzero,hy.mixed,j] using hn⟩
  change (oneRef y) ∈ _ ∧ nonzero (cell (cgrid y) (oneRef y).1 (oneRef y).2) = true at h
  obtain ⟨hi,hj⟩ := mem_pairs.mp h.1
  rw [hy.top_eq] at hi
  rw [hy.ny_eq] at hj
  let a : Fin B.topSize := ⟨_,hi⟩
  let b : Fin Xᶜ.card := ⟨_,hj⟩
  refine ⟨a,b,rfl,?_⟩
  rw [← hy.mixed]
  exact of_decide_eq_true h.2

private def makeRows (rows old fresh : ℕ) (a f : ℕ → ℕ → Cell) : Grid :=
  (List.range rows).map fun i ↦ (List.range old).map (a i) ++ (List.range fresh).map (f i)

@[fun_prop] private theorem fast_makeRows {α : Type} [Wire α] {rows old fresh : α → ℕ}
    {a f : α → ℕ → ℕ → Cell} (hr : Fast rows) (ho : Fast old) (hs : Fast fresh)
    (ha : Fast (fun p : (α × ℕ) × ℕ ↦ a p.1.1 p.1.2 p.2))
    (hf : Fast (fun p : (α × ℕ) × ℕ ↦ f p.1.1 p.1.2 p.2)) :
    Fast (fun x ↦ makeRows (rows x) (old x) (fresh x) (a x) (f x)) := by
  unfold makeRows
  apply fast_map (fast_comp fast_range hr)
  apply fast_append
  · exact fast_map (fast_comp fast_range (fast_comp ho fast_fst)) ha
  · exact fast_map (fast_comp fast_range (fast_comp hs fast_fst)) hf

private def qval (u : Cell) : ℚ := val u
private def asRows (g : Grid) := g.map (List.map qval)
private def factorRows {X : Finset (Fin m)} (F : Factor X s) :=
  List.ofFn fun i : Fin F.rows ↦
    (List.ofFn fun j : Fin X.card ↦ (F.matrix i (.inl (ord X j)) : ℚ)) ++
    List.ofFn (fun j ↦ (F.matrix i (.inr j) : ℚ))

private theorem map_range {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n ↦ f i) := by
  apply List.ext_getElem <;> simp

private theorem makeRows_eq (r n k : ℕ) (a f : ℕ → ℕ → Cell)
    (A : Matrix (Fin r) (Fin n) ℤ) (F : Matrix (Fin r) (Fin k) ℤ)
    (ha : ∀ i : Fin r, ∀ j : Fin n, val (a i j) = A i j)
    (hf : ∀ i : Fin r, ∀ j : Fin k, val (f i j) = F i j) :
    asRows (makeRows r n k a f) = List.ofFn (fun i : Fin r ↦
      (List.ofFn (fun j : Fin n ↦ (A i j : ℚ))) ++ List.ofFn (fun j : Fin k ↦ (F i j : ℚ))) := by
  simp [asRows,makeRows,map_range,List.map_ofFn,qval,Function.comp_def,ha,hf]

private def mulCell (u v : Cell) : Cell := pack (val u * val v)
@[fun_prop] private theorem fast_mulCell {α} [Wire α] {u v : α → Cell} (hu : Fast u) (hv : Fast v) :
    Fast (fun x ↦ mulCell (u x) (v x)) :=
  fast_comp (g := fun x ↦ (u x,v x)) (finite_fast (fun p : Cell × Cell ↦ mulCell p.1 p.2)) (fast_pair hu hv)

private def twoGrids (y : Blocks) : Grid × Grid :=
  let ref := oneRef y
  let f := fun i (_ : ℕ) ↦ mulCell (cell (cgrid y) i ref.2) (cell (cgrid y) ref.1 ref.2)
  (makeRows (top y) (nx y) 1 (cell (dgrid y)) f,
    makeRows 1 (ny y) 1 (fun _ j ↦ cell (cgrid y) ref.1 j) (fun _ _ ↦ pack 1) ++
    makeRows (bot y) (ny y) 1 (cell (egrid y)) (fun _ _ ↦ pack 0))

private theorem fast_twoGrids : Fast twoGrids := by
  have h : Fast oneRef := by unfold oneRef; fun_prop
  unfold twoGrids
  apply fast_pair
  · apply fast_makeRows <;> fun_prop
  · apply fast_append <;> apply fast_makeRows <;> fun_prop

private theorem factorRows_right {Y : Finset (Fin m)} (V : Matrix (Fin h) ↥Y ℤ)
    (E : Matrix (Fin q) ↥Y ℤ) (F : Matrix (Fin h) (Fin s) ℤ) :
    factorRows (rightBlock V E F) =
      (List.ofFn (fun i : Fin h ↦ (List.ofFn (fun j : Fin Y.card ↦ (V i (ord Y j) : ℚ))) ++
        List.ofFn (fun j : Fin s ↦ (F i j : ℚ)))) ++
      (List.ofFn (fun i : Fin q ↦ (List.ofFn (fun j : Fin Y.card ↦ (E i (ord Y j) : ℚ))) ++
        List.ofFn (fun _ : Fin s ↦ (0 : ℚ)))) := by
  unfold factorRows rightBlock
  rw [List.ofFn_add]
  have eq (i : Fin h) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right h q) i) = Sum.inl i :=
    finSumFinEquiv_symm_apply_castAdd i
  simp [fromBlocks,eq]

private theorem grids_two {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    (hA : FullRowRankTU A) (hM : RepresentsAll A M₀) (hs : TwoSeparation M₀ X) :
    let out := twoGrids (blocks (IO.packet A X))
    ∃ (L : Factor X 1) (R : Factor Xᶜ 1), asRows out.1 = factorRows L ∧ asRows out.2 = factorRows R ∧
      FullRowRankTU L.matrix ∧ FullRowRankTU R.matrix ∧ LabelledSum 2 M₀ L R ∧
      KernelGluing A L R (fun a b ↦ a 0+b 0 = 0) := by
  let y := blocks (IO.packet A X)
  let B := blocksFromTableau hA hM (effectiveTableau A X hA hM)
  have hy : Describes y B := normalized_blocks hA hM
  have hc : BinaryMatroids.connectivity M₀ X = 1 := by have := hs.1.2; omega
  obtain ⟨k,j,he,hn⟩ := one_ref_good hy hc
  let c := ord Xᶜ j
  let U : Matrix (Fin B.topSize) (Fin 1) ℤ := fun i _ ↦ B.C i c * B.C k c
  let V : Matrix (Fin 1) ↥(Xᶜ) ℤ := fun _ ↦ B.C k
  let F : Matrix (Fin 1) (Fin 1) ℤ := 1
  obtain ⟨huv,hv,hi,hl,hr⟩ := one_interface_at B hc k c hn
  have all := two_factors_of_interface hA hM hs B U V huv hv k hi hl hr
  refine ⟨_,_,?_,?_,all⟩
  · change asRows (twoGrids y).1 = factorRows (leftBlock B.D U F)
    simp only [twoGrids,he,hy.top_eq,hy.nx_eq]
    unfold factorRows leftBlock
    rw [show U * F = U from Matrix.mul_one U]
    apply makeRows_eq _ _ _ _ _ (fun i j ↦ B.D i (ord X j)) U
    · exact hy.left
    · intro i a
      change val (pack _) = U i a
      rw [hy.mixed,hy.mixed]
      apply val_pack
      have ht := ternary_of_tu hl i (.inr a)
      change Polyhedra.Ternary ((U*(1 : Matrix (Fin 1) (Fin 1) ℤ)) i a) at ht
      simpa using ht
  · change asRows (twoGrids y).2 = factorRows (rightBlock V B.E F)
    rw [factorRows_right]
    simp only [twoGrids,he,hy.ny_eq,hy.bot_eq,asRows,List.map_append]
    congr 1
    · apply makeRows_eq _ _ _ _ _ (fun i j ↦ V i (ord Xᶜ j)) F
      · intro i l; exact hy.mixed k l
      · intro i l
        fin_cases i; fin_cases l; decide
    · apply makeRows_eq _ _ _ _ _ (fun i j ↦ B.E i (ord Xᶜ j)) 0
      · exact hy.right
      · intro i l; rfl

/-- Any unit minor of the right size may be used. This allows the bit
algorithm to choose the first one in its finite enumeration. -/
private theorem coords_for_minor {I J : Type} [Fintype I] [Fintype J] (C : Matrix I J ℤ)
    (ht : C.IsTotallyUnimodular) (hr : (C.map (Int.castRingHom ℚ)).rank = h)
    (p : Fin h → I) (c : Fin h → J) (hd : IsUnit (C.submatrix p c).det) :
    let H := C.submatrix p c
    let V := H⁻¹ * C.submatrix p id
    C = C.submatrix id c * V ∧ V.IsTotallyUnimodular ∧ V.submatrix id c = 1 := by
  classical
  intro H V
  obtain ⟨_,c₀,V₀,_,h₀,_,_⟩ := mixed_coordinates C ht hr
  let U₀ := C.submatrix id c₀
  let W := U₀.submatrix p id
  let K := V₀.submatrix id c
  have e₁ : W * K = H := by
    ext i j
    exact (congrFun (congrFun h₀ (p i)) (c j)).symm
  have e₂ : W * V₀ = C.submatrix p id := by
    ext i j
    exact (congrFun (congrFun h₀ (p i)) j).symm
  have e₃ : U₀ * K = C.submatrix id c := by
    ext i j
    exact (congrFun (congrFun h₀ i) (c j)).symm
  have hinv : K * H⁻¹ * W = 1 := mul_eq_one_comm.mp (show W * (K * H⁻¹) = 1 by
    rw [← Matrix.mul_assoc,e₁,H.mul_nonsing_inv hd])
  have hv : (H.fromCols (C.submatrix p id)).IsTotallyUnimodular := by
    have he : H.fromCols (C.submatrix p id) = C.submatrix p (Sum.elim c id) := by ext i (j | j) <;> rfl
    exact he ▸ ht.submatrix _ _
  refine ⟨?_,Polyhedra.tu_basis_coordinates _ _ hv hd,H.nonsing_inv_mul hd⟩
  calc
    C = U₀*V₀ := h₀
    _ = U₀*(K*H⁻¹*W)*V₀ := by rw [hinv,Matrix.mul_one]
    _ = C.submatrix id c * V := by rw [← e₃]; dsimp only [V]; rw [← e₂]; simp only [Matrix.mul_assoc]

private abbrev Ref := (ℕ × ℕ) × (ℕ × ℕ)
private def refs (y : Blocks) : List Ref :=
  let ps := pairs (top y) (ny y)
  ps.flatMap (fun a ↦ ps.map (fun b ↦ (a,b)))

private def minorValue (a b c d : Cell) := val a * val d - val b * val c
private def testMinor (a b c d : Cell) := decide (minorValue a b c d ≠ 0)

private theorem fast_cell4 {α β} [Wire α] [Wire β] (f : Cell → Cell → Cell → Cell → β)
    {a b c d : α → Cell} (ha : Fast a) (hb : Fast b) (hc : Fast c) (hd : Fast d) :
    Fast (fun x ↦ f (a x) (b x) (c x) (d x)) :=
  fast_comp (g := fun x ↦ (a x,b x,c x,d x))
    (finite_fast (fun p : Cell × Cell × Cell × Cell ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)) (fast_pair ha (fast_pair hb (fast_pair hc hd)))

private def hasMinor (y : Blocks) (v : Ref) :=
  let g := cell (cgrid y)
  testMinor (g v.1.1 v.1.2) (g v.1.1 v.2.2) (g v.2.1 v.1.2) (g v.2.1 v.2.2)

private def twoRef (y : Blocks) := select (refs y) (hasMinor y)

@[fun_prop] private theorem fast_twoRef : Fast twoRef := by
  unfold twoRef
  apply fast_select
  · unfold refs; fun_prop
  · unfold hasMinor
    apply fast_cell4 <;> fun_prop

private theorem mem_refs (y : Blocks) (u : Ref) : u ∈ refs y ↔
    (u.1.1 < top y ∧ u.1.2 < ny y) ∧ u.2.1 < top y ∧ u.2.2 < ny y := by
  obtain ⟨a,b⟩ := u
  simp [refs,mem_pairs]

private def refVal {a b : ℕ} (p : Fin 2 → Fin a) (c : Fin 2 → Fin b) : Ref :=
  (((p 0).val,(c 0).val),((p 1).val,(c 1).val))

private theorem hasMinor_eq {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    {y : Blocks} {B : CutBlocks A M₀ X} (hy : Describes y B) (p : Fin 2 → Fin B.topSize)
    (c : Fin 2 → Fin Xᶜ.card) : hasMinor y (refVal p c) =
      decide ((B.C.submatrix p (ord Xᶜ ∘ c)).det ≠ 0) := by
  simp only [hasMinor,testMinor,minorValue,refVal,hy.mixed,det_fin_two,submatrix_apply,Function.comp_apply]

private theorem two_ref_good {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    {y : Blocks} {B : CutBlocks A M₀ X} (hy : Describes y B) (hc : BinaryMatroids.connectivity M₀ X = 2) :
    ∃ (p : Fin 2 → Fin B.topSize) (c : Fin 2 → Fin Xᶜ.card), twoRef y = refVal p c ∧
      IsUnit (B.C.submatrix p (ord Xᶜ ∘ c)).det := by
  have ht : B.C.IsTotallyUnimodular := B.tu.submatrix Sum.inl Sum.inr
  obtain ⟨p,c₀,_,hd,_⟩ := mixed_coordinates B.C ht (B.cutRank.trans hc)
  let c := (ord Xᶜ).symm ∘ c₀
  have hc₀ : ord Xᶜ ∘ c = c₀ := by ext i; simp [c]
  have hl : refVal p c ∈ refs y := by
    rw [mem_refs,hy.top_eq,hy.ny_eq]
    exact ⟨⟨(p 0).isLt,(c 0).isLt⟩,(p 1).isLt,(c 1).isLt⟩
  have h := select_good (refs y) (hasMinor y) ⟨_,hl,by rw [hasMinor_eq hy,hc₀]; exact decide_eq_true hd.ne_zero⟩
  change twoRef y ∈ refs y ∧ hasMinor y (twoRef y) = true at h
  have limits := (mem_refs ..).mp h.1
  rw [hy.top_eq,hy.ny_eq] at limits
  let a : Fin 2 → Fin B.topSize := ![⟨_,limits.1.1⟩,⟨_,limits.2.1⟩]
  let b : Fin 2 → Fin Xᶜ.card := ![⟨_,limits.1.2⟩,⟨_,limits.2.2⟩]
  have he : twoRef y = refVal a b := rfl
  refine ⟨a,b,he,?_⟩
  have hn : (B.C.submatrix a (ord Xᶜ ∘ b)).det ≠ 0 :=
    of_decide_eq_true (by rw [← hasMinor_eq hy,← he]; exact h.2)
  obtain ⟨v,hv⟩ := (isTotallyUnimodular_iff_fintype B.C).mp ht (Fin 2) a (ord Xᶜ ∘ b)
  rw [← hv] at hn ⊢
  cases v <;> simp at hn ⊢

private def cramerCell (second : Bool) (a b c d u v : Cell) :=
  pack (minorValue a b c d * (if second then val a * val v - val c * val u else val d * val u - val b * val v))

private def coordinate (y : Blocks) (ref : Ref) (second : Bool) (j : ℕ) :=
  let g := cell (cgrid y)
  cramerCell second (g ref.1.1 ref.1.2) (g ref.1.1 ref.2.2) (g ref.2.1 ref.1.2) (g ref.2.1 ref.2.2)
    (g ref.1.1 j) (g ref.2.1 j)

@[fun_prop] private theorem fast_coordinate {α} [Wire α] {y : α → Blocks} {ref : α → Ref} {b : α → Bool}
    {j : α → ℕ} (hy : Fast y) (hr : Fast ref) (hb : Fast b) (hj : Fast j) :
    Fast (fun x ↦ coordinate (y x) (ref x) (b x) (j x)) := by
  let g := fun x ↦ cell (cgrid (y x))
  let args (x : α) := (b x,g x (ref x).1.1 (ref x).1.2,g x (ref x).1.1 (ref x).2.2,
    g x (ref x).2.1 (ref x).1.2,g x (ref x).2.1 (ref x).2.2,g x (ref x).1.1 (j x),g x (ref x).2.1 (j x))
  exact fast_comp (g := args) (finite_fast (fun p : Bool × Cell × Cell × Cell × Cell × Cell × Cell ↦
    cramerCell p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)) (by unfold args g; fun_prop)

private theorem cramer_values (H : Matrix (Fin 2) (Fin 2) ℤ) (hd : IsUnit H.det)
    (x b : Fin 2 → ℤ) (he : H *ᵥ x = b) :
    H.det * (H 1 1 * b 0 - H 0 1 * b 1) = x 0 ∧
    H.det * (H 0 0 * b 1 - H 1 0 * b 0) = x 1 := by
  have hh : H.det * H.det = 1 := by rcases Int.isUnit_iff.mp hd with v | v <;> simp [v]
  rw [← he]
  constructor
  · calc
      _ = (H.det*H.det)*x 0 := by simp [det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]; ring
      _ = _ := by rw [hh,one_mul]
  · calc
      _ = (H.det*H.det)*x 1 := by simp [det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]; ring
      _ = _ := by rw [hh,one_mul]

private theorem coordinate_good {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    {y : Blocks} {B : CutBlocks A M₀ X} (hy : Describes y B) (p : Fin 2 → Fin B.topSize)
    (c : Fin 2 → Fin Xᶜ.card) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ) (hV : V.IsTotallyUnimodular)
    (hd : IsUnit (B.C.submatrix p (ord Xᶜ ∘ c)).det) (huv : B.C = B.C.submatrix id (ord Xᶜ ∘ c) * V)
    (j : Fin Xᶜ.card) (b : Bool) : val (coordinate y (refVal p c) b j) = V (if b then 1 else 0) (ord Xᶜ j) := by
  let H := B.C.submatrix p (ord Xᶜ ∘ c)
  let l := ord Xᶜ j
  have hb : H *ᵥ (V.col l) = fun k ↦ B.C (p k) l := by
    funext k
    exact (congrFun (congrFun huv (p k)) l).symm
  have hvals := cramer_values H hd _ _ hb
  simp only [H,Matrix.det_fin_two,submatrix_apply,Function.comp_apply,Matrix.col_apply,l] at hvals
  cases b <;> simp only [coordinate,refVal,cramerCell,minorValue,hy.mixed,Bool.false_eq_true,↓reduceIte]
  · rw [hvals.1]
    exact val_pack (ternary_of_tu hV ..)
  · rw [hvals.2]
    exact val_pack (ternary_of_tu hV ..)

private def signZ (b : Bool) : ℤ := if b then -1 else 1
private def signUnit (b : Bool) : ℤˣ := if b then -1 else 1
private theorem val_signUnit (b : Bool) : (signUnit b : ℤ) = signZ b := by cases b <;> rfl
private theorem signZ_ne (b : Bool) : signZ b ≠ 0 := by cases b <;> decide
private theorem signZ_unit (b : Bool) : IsUnit (signZ b) := val_signUnit b ▸ (signUnit b).isUnit
private theorem unit_sign {z : ℤ} (h : IsUnit z) : ∃ b : Bool, signZ b = z := by
  rcases Int.isUnit_iff.mp h with e | e
  · exact ⟨false,e.symm⟩
  · exact ⟨true,e.symm⟩
private theorem sq_unit {z : ℤ} (h : IsUnit z) : z*z = 1 := by
  rcases Int.isUnit_iff.mp h with e | e <;> simp [e]

/-- Propagating a terminal sign along a walk records the private row chosen
at each edge. A nonzero terminal value is necessary even for a trivial walk. -/
private def Gain {I J : Type} (E : Matrix I J ℤ) (term : J → ℤ) :
    {a b : J} → (columnGraph E).Walk a b → Bool → Prop
  | _, b, .nil, v => signZ v = term b
  | a, _, .cons (v := k) _ w, v => ∃ (i : I) (u : Bool), E i a ≠ 0 ∧ E i k ≠ 0 ∧
      signZ v = -(E i a)*E i k*signZ u ∧ Gain E term w u

private def Reached {I J : Type} (E : Matrix I J ℤ) (term : J → ℤ) (n : ℕ) (a : J) (v : Bool) :=
  ∃ (b : J) (w : (columnGraph E).Walk a b), w.length = n ∧ Gain E term w v

private theorem reached_zero {I J : Type} (E : Matrix I J ℤ) (term : J → ℤ) (a : J) (v : Bool) :
    Reached E term 0 a v ↔ signZ v = term a := by
  constructor
  · rintro ⟨b,w,hw,hv⟩
    cases w with
    | nil => exact hv
    | cons _ _ => simp at hw
  · exact fun h ↦ ⟨a,.nil,rfl,h⟩

private theorem reached_succ {I J : Type} (E : Matrix I J ℤ) (term : J → ℤ) (n : ℕ) (a : J) (v : Bool) :
    Reached E term (n+1) a v ↔ ∃ (i : I) (k : J) (u : Bool), a ≠ k ∧ E i a ≠ 0 ∧ E i k ≠ 0 ∧
      signZ v = -(E i a)*E i k*signZ u ∧ Reached E term n k u := by
  constructor
  · rintro ⟨b,w,hw,hg⟩
    cases w with
    | nil => simp at hw
    | @cons _ k _ h w =>
      obtain ⟨i,u,ha,hk,he,hu⟩ := hg
      exact ⟨i,k,u,h.1,ha,hk,he,b,w,by simpa using hw,hu⟩
  · rintro ⟨i,k,u,hne,ha,hk,he,b,w,hw,hu⟩
    have hedge : (columnGraph E).Adj a k := ⟨hne,i,ha,hk⟩
    exact ⟨b,.cons hedge w,by simp [hw],i,u,ha,hk,he,hu⟩

private theorem walk_gains {I J : Type} {E : Matrix I J ℤ} (htu : E.IsTotallyUnimodular)
    {term : J → ℤ} {a b : J} (w : (columnGraph E).Walk a b) (hb : IsUnit (term b)) :
    ∃ v : Bool, Gain E term w v := by
  induction w with
  | nil => exact unit_sign hb
  | @cons a k b hedge w ih =>
    obtain ⟨u,hu⟩ := ih hb
    obtain ⟨i,ha,hk⟩ := hedge.2
    obtain ⟨v,hv⟩ := unit_sign (((tu_entry_unit htu ha).neg.mul (tu_entry_unit htu hk)).mul (signZ_unit u))
    exact ⟨v,i,u,ha,hk,hv,hu⟩

private theorem gain_end {I J : Type} {E : Matrix I J ℤ} {term : J → ℤ} {a b : J}
    (w : (columnGraph E).Walk a b) {v : Bool} (h : Gain E term w v) : term b ≠ 0 := by
  induction w generalizing v with
  | nil => exact (show signZ v = term _ from h) ▸ signZ_ne v
  | cons _ w ih => obtain ⟨_,u,_,_,_,hg⟩ := h; exact ih hg

private theorem gain_trace {I J : Type} {E : Matrix I J ℤ} (htu : E.IsTotallyUnimodular)
    {term : J → ℤ} {a b : J} (w : (columnGraph E).Walk a b) {v : Bool} (h : Gain E term w v) :
    ∃ (d : Fin w.length → I) (z : Fin (w.length+1) → ℤˣ),
      (z 0 : ℤ) = signZ v ∧ (z (Fin.last _) : ℤ) = term b ∧ ∀ i : Fin w.length,
        let l := E (d i) (w.getVert i)
        let r := E (d i) (w.getVert (i.val+1))
        l ≠ 0 ∧ r ≠ 0 ∧ l*(z i.castSucc : ℤ) + r*(z i.succ : ℤ) = 0 := by
  induction w generalizing v with
  | nil =>
    exact ⟨Fin.elim0,fun _ ↦ signUnit v,val_signUnit _,(val_signUnit _).trans h,fun l ↦ l.elim0⟩
  | @cons a k b hedge w ih =>
    obtain ⟨i,u,ha,hk,he,hu⟩ := h
    obtain ⟨d,z,hz,hend,hrel⟩ := ih hu
    let d' : Fin (w.length+1) → I := Fin.cases i d
    let z' : Fin ((w.length+1)+1) → ℤˣ := Fin.cases (signUnit v) z
    refine ⟨d',z',val_signUnit v,?_,?_⟩
    · exact hend
    · intro l
      refine Fin.cases ?_ (fun t ↦ ?_) l
      · have hsq := sq_unit (tu_entry_unit htu ha)
        change E i a ≠ 0 ∧ E i (w.getVert 0) ≠ 0 ∧ E i a*(signUnit v : ℤ) + E i (w.getVert 0)*(z 0 : ℤ) = 0
        rw [w.getVert_zero,val_signUnit,he,hz]
        refine ⟨ha,hk,?_⟩
        linear_combination -(E i k * signZ u) * hsq
      · exact hrel t

/-- A globally shortest color-changing walk has no private-row chords. -/
private def walkMinor {I J : Type} {E : Matrix I J ℤ} (htu : E.IsTotallyUnimodular)
    {a b : J} (w : (columnGraph E).Walk a b) (pos : 0 < w.length)
    (minimal : ∀ w' : (columnGraph E).Walk a b, w.length ≤ w'.length)
    (d : Fin w.length → I) (hd : ∀ i : Fin w.length, E (d i) (w.getVert i) ≠ 0 ∧
      E (d i) (w.getVert (i.val+1)) ≠ 0) : PathMinor E where
  length := w.length
  positive := pos
  row := d
  col := fun j ↦ w.getVert j
  leftUnit := fun i ↦ tu_entry_unit htu (hd i).1
  rightUnit := fun i ↦ tu_entry_unit htu (hd i).2
  off := by
    intro i l h₀ h₁
    by_contra hn
    have near (s t : Fin (w.length+1)) (hs : E (d i) (w.getVert s) ≠ 0)
        (ht : E (d i) (w.getVert t) ≠ 0) : t.val ≤ s.val+1 := by
      have hh : ∃ v : (columnGraph E).Walk (w.getVert s) (w.getVert t), v.length ≤ 1 := by
        by_cases he : w.getVert s = w.getVert t
        · exact ⟨.copy (.nil : (columnGraph E).Walk (w.getVert s) (w.getVert s)) rfl he,by simp⟩
        · have ha : (columnGraph E).Adj (w.getVert s) (w.getVert t) := ⟨he,d i,hs,ht⟩
          exact ⟨ha.toWalk,by simp⟩
      obtain ⟨v,hv⟩ := hh
      have h := minimal (((w.take s).append v).append (w.drop t))
      rw [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_length] at h
      have := t.isLt
      omega
    have hL := near l i.succ hn (hd i).2
    have hR := near i.castSucc l (hd i).1 hn
    change i.val+1 ≤ l.val+1 at hL
    change l.val ≤ i.val+1 at hR
    exact Or.elim (show l.val = i.val ∨ l.val = i.val+1 by omega)
      (fun he ↦ h₀ (Fin.ext he)) (fun he ↦ h₁ (Fin.ext he))

private theorem extend_with_trace {I J K L : Type} {E : Matrix I J ℤ} (P : PathMinor E)
    (z : Fin (P.length+1) → ℤˣ) (hs : ∀ i : Fin P.length,
      E (P.row i) (P.col i.castSucc) * (z i.castSucc : ℤ) + E (P.row i) (P.col i.succ) * (z i.succ : ℤ) = 0)
    (D : Matrix K L ℤ) (W : Matrix K J ℤ) (hTU : (fromBlocks D W 0 E).IsTotallyUnimodular)
    (hzero : ∀ j, j ≠ 0 → j ≠ Fin.last _ → W.col (P.col j) = 0) :
    ColumnExtension D (fun i ↦ (z 0 : ℤ)*W i (P.col 0) + (z (Fin.last _) : ℤ)*W i (P.col (Fin.last _))) := by
  let last := z (Fin.last _)
  let z' := fun j ↦ z j * last⁻¹
  have hlast : z' (Fin.last _) = 1 := by simp [z',last]
  have hker : (E.submatrix P.row P.col) *ᵥ (fun j ↦ (z' j : ℤ)) = 0 := by
    ext i
    change ∑ j, E (P.row i) (P.col j) * (z' j : ℤ) = 0
    rw [sum_two_support (a := i.castSucc) (b := i.succ) (ne_of_lt Fin.castSucc_lt_succ) _
      (fun j hn he ↦ by rw [P.off i j hn he,zero_mul])]
    simp only [z',Units.val_mul,← mul_assoc,← add_mul,hs,zero_mul]
  have h := P.contractWith z' hlast hker D W hTU hzero
  change ColumnExtension D _ at h
  convert h.sign last using 1
  funext i
  simp [z',mul_add,last,mul_comm,mul_left_comm,mul_assoc]
  rw [← mul_assoc,sq_unit (z (Fin.last _)).isUnit,one_mul]

@[fun_prop] private theorem fast_any {α β : Type} [Wire α] [Wire β] {l : α → List β}
    {f : α → β → Bool} (hl : Fast l) (hf : Fast (fun q : α × β ↦ f q.1 q.2)) :
    Fast (fun x ↦ (l x).any (f x)) := anyWithInput hl hf

private def coord (y : Blocks) := coordinate y (twoRef y)
@[fun_prop] private theorem fast_coord {α} [Wire α] {y : α → Blocks} {b : α → Bool} {j : α → ℕ}
    (hy : Fast y) (hb : Fast b) (hj : Fast j) : Fast (fun x ↦ coord (y x) (b x) (j x)) :=
  fast_coordinate hy (fast_comp (g := y) fast_twoRef hy) hb hj

private def isSign (v : Cell) (b : Bool) := decide (signZ b = val v)
private def takeSign (v : Cell) (b : Bool) := if b then v.1 else v.2
private def edgeOK (l r : Cell) (b u : Bool) := nonzero l && nonzero r &&
  decide (signZ b = -(val l)*val r*signZ u)

@[fun_prop] private theorem fast_isSign {α} [Wire α] {v : α → Cell} {b : α → Bool} (hv : Fast v) (hb : Fast b) :
    Fast (fun x ↦ isSign (v x) (b x)) := fast_comp (g := fun x ↦ (v x,b x))
      (finite_fast (fun p : Cell × Bool ↦ isSign p.1 p.2)) (fast_pair hv hb)

@[fun_prop] private theorem fast_takeSign {α} [Wire α] {v : α → Cell} {b : α → Bool} (hv : Fast v) (hb : Fast b) :
    Fast (fun x ↦ takeSign (v x) (b x)) := fast_comp (g := fun x ↦ (v x,b x))
      (finite_fast (fun p : Cell × Bool ↦ takeSign p.1 p.2)) (fast_pair hv hb)

@[fun_prop] private theorem fast_edgeOK {α} [Wire α] {l r : α → Cell} {b u : α → Bool}
    (hl : Fast l) (hr : Fast r) (hb : Fast b) (hu : Fast u) :
    Fast (fun x ↦ edgeOK (l x) (r x) (b x) (u x)) := fast_comp (g := fun x ↦ (l x,r x,b x,u x))
      (finite_fast (fun p : Cell × Cell × Bool × Bool ↦ edgeOK p.1 p.2.1 p.2.2.1 p.2.2.2))
      (fast_pair hl (fast_pair hr (fast_pair hb hu)))

private def bitAt (xs : List Cell) (i : ℕ) (b : Bool) := takeSign (xs.getD i (false,false)) b
private def levelsBase (y : Blocks) := (List.range (ny y)).map fun j ↦ (isSign (coord y true j) true,isSign (coord y true j) false)
private def nextBit (y : Blocks) (xs : List Cell) (j : ℕ) (b : Bool) :=
  (pairs (bot y) (ny y)).any fun p ↦ decide (j ≠ p.2) && [false,true].any fun u ↦
    edgeOK (cell (egrid y) p.1 j) (cell (egrid y) p.1 p.2) b u && bitAt xs p.2 u
private def levelsNext (y : Blocks) (xs : List Cell) :=
  (List.range (ny y)).map (fun j ↦ (nextBit y xs j true,nextBit y xs j false))
private def levels (y : Blocks) (n : ℕ) :=
  (List.range n).foldl (fun xs _ ↦ levelsNext y xs) (levelsBase y)

private theorem fast_base : Fast levelsBase := by unfold levelsBase; fun_prop
@[fun_prop] private theorem fast_nextBit {α} [Wire α] {y : α → Blocks} {l : α → List Cell} {j : α → ℕ}
    {b : α → Bool} (hy : Fast y) (hl : Fast l) (hj : Fast j) (hb : Fast b) :
    Fast (fun x ↦ nextBit (y x) (l x) (j x) (b x)) := by unfold nextBit bitAt; fun_prop
private theorem fast_levelPair : Fast (fun p : Blocks × ℕ ↦ levels p.1 p.2) := by
  unfold levels
  apply foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun y l (_ : ℕ) ↦ levelsNext y l) (fast_fst : Fast (Prod.fst : Blocks × ℕ → Blocks)) (fast_comp (g := Prod.snd) fast_range fast_snd)
    (fast_comp (g := Prod.fst) fast_base fast_fst)
    (show Fast (fun p : (Blocks × List Cell) × ℕ ↦ levelsNext p.1.1 p.1.2) by unfold levelsNext; fun_prop)
    (growth := fun p ↦ ny p.1 * 9)
  · exact polyBounded (show Fast (fun p : Blocks × ℕ ↦ ny p.1 * 9) by fun_prop)
  · intro p l _ _
    apply Nat.le_add_left_of_le
    have h := enc_list_bound (Wire.enc (α := Cell)) (levelsNext p.1 l) 4 (by
      rintro ⟨a,b⟩ _; cases a <;> cases b <;> decide)
    change ((encList (Wire.enc (α := Cell))) (levelsNext p.1 l)).length ≤ _
    simpa [levelsNext] using h

@[fun_prop] private theorem fast_levels {α} [Wire α] {y : α → Blocks} {n : α → ℕ} (hy : Fast y) (hn : Fast n) :
    Fast (fun x ↦ levels (y x) (n x)) := fast_comp (g := fun x ↦ (y x,n x)) fast_levelPair (fast_pair hy hn)

private theorem levels_succ (y : Blocks) (n : ℕ) : levels y (n+1) = levelsNext y (levels y n) := by
  simp [levels,List.range_succ,List.foldl_append]

private def ValidCoords {J : Type} {n : ℕ} (y : Blocks) (V : Matrix (Fin 2) J ℤ) (cols : Fin n ≃ J) :=
  ∀ (b : Bool) (j : Fin n), val (coord y b j) = V (if b then 1 else 0) (cols j)

private theorem nextBit_iff {y : Blocks} {xs : List Cell} (j : ℕ) (b : Bool) :
    nextBit y xs j b = true ↔ ∃ (i k : ℕ) (u : Bool), i < bot y ∧ k < ny y ∧ j ≠ k ∧
      val (cell (egrid y) i j) ≠ 0 ∧ val (cell (egrid y) i k) ≠ 0 ∧
      signZ b = -(val (cell (egrid y) i j))*val (cell (egrid y) i k)*signZ u ∧ bitAt xs k u = true := by
  simp only [nextBit,List.any_eq_true,mem_pairs,Bool.and_eq_true,decide_eq_true_eq,edgeOK,nonzero]
  constructor
  · rintro ⟨⟨i,k⟩,⟨hi,hk⟩,hne,u,_,⟨⟨hl,hr⟩,he⟩,hu⟩
    exact ⟨i,k,u,hi,hk,hne,hl,hr,he,hu⟩
  · rintro ⟨i,k,u,hi,hk,hne,hl,hr,he,hu⟩
    exact ⟨(i,k),⟨hi,hk⟩,hne,u,by cases u <;> simp,⟨⟨hl,hr⟩,he⟩,hu⟩

private theorem level_correct {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    {y : Blocks} {B : CutBlocks A M₀ X} (hy : Describes y B) {V : Matrix (Fin 2) ↥(Xᶜ) ℤ}
    (hv : ValidCoords y V (ord Xᶜ).toEquiv) (n : ℕ) (j : Fin Xᶜ.card) (b : Bool) :
    bitAt (levels y n) j b = true ↔ Reached B.E (V 1) n (ord Xᶜ j) b := by
  have hj : j.val < ny y := hy.ny_eq.symm ▸ j.isLt
  induction n generalizing j b with
  | zero =>
    rw [reached_zero]
    change takeSign (((List.range (ny y)).map _).getD j _) b = true ↔ _
    rw [get_map_range _ _ _ hj]
    have hh : val (coord y true j) = V 1 (ord Xᶜ j) := hv true j
    cases b <;> simp [takeSign,isSign,hh]
  | succ n ih =>
    rw [levels_succ,reached_succ]
    change takeSign (((List.range (ny y)).map _).getD j _) b = true ↔ _
    rw [get_map_range _ _ _ hj]
    have hh (v : Bool) : takeSign (nextBit y (levels y n) j true,nextBit y (levels y n) j false) v =
        nextBit y (levels y n) j v := by cases v <;> rfl
    rw [hh,nextBit_iff]
    constructor
    · rintro ⟨i,k,u,hi,hk,hne,hl,hr,he,hu⟩
      let a : Fin B.bottomSize := ⟨i,hy.bot_eq ▸ hi⟩
      let c : Fin Xᶜ.card := ⟨k,hy.ny_eq ▸ hk⟩
      have el := hy.right a j
      have er := hy.right a c
      have hne' : (ord Xᶜ) j ≠ (ord Xᶜ) c := fun h ↦ hne (congrArg Fin.val ((ord Xᶜ).injective h))
      exact ⟨a,ord Xᶜ c,u,hne',el ▸ hl,er ▸ hr,by rw [← el,← er]; exact he,
        (ih c u (by exact hk)).mp hu⟩
    · rintro ⟨i,k,u,hne,hl,hr,he,hu⟩
      obtain ⟨c,rfl⟩ := (ord Xᶜ).surjective k
      have hc : c.val < ny y := by rw [hy.ny_eq]; exact c.isLt
      refine ⟨i.val,c.val,u,by rw [hy.bot_eq]; exact i.isLt,hc,
        fun h ↦ hne (congrArg (ord Xᶜ) (Fin.ext h)),?_,?_,?_,(ih c u hc).mpr hu⟩
      · rwa [hy.right]
      · rwa [hy.right]
      · rwa [hy.right,hy.right]

private theorem colors_reachable {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    (B : CutBlocks A M₀ X) (ground : M₀.E = Set.univ) {S : Set (Set (Fin m))}
    (hv : VirtualSeparators M₀ S) (hs : ThreeSeparation M₀ S X)
    (U : Matrix (Fin B.topSize) (Fin 2) ℤ) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ) (hc : B.C = U*V) :
    ∃ a b, V 0 a ≠ 0 ∧ V 1 b ≠ 0 ∧ (columnGraph B.E).Reachable a b := by
  classical
  let red := {j | V 0 j ≠ 0}
  let blue := {j | V 1 j ≠ 0}
  by_cases ho : ∃ j, j ∈ red ∧ j ∈ blue
  · obtain ⟨a,ha,hb⟩ := ho
    exact ⟨a,a,ha,hb,.refl a⟩
  have hdis : Disjoint red blue := Set.disjoint_left.mpr (fun _ h₁ h₂ ↦ ho ⟨_,h₁,h₂⟩)
  obtain ⟨P,ha,hb,_⟩ := right_colored_path B ground hv hs red blue hdis (U.col 0) (U.col 1) (V 0) (V 1)
    (fun j hj i ↦ by rw [hc,Matrix.mul_apply,Fin.sum_univ_two]; simp [show V 1 j = 0 from not_not.mp hj])
    (fun j hj i ↦ by rw [hc,Matrix.mul_apply,Fin.sum_univ_two]; simp [show V 0 j = 0 from not_not.mp hj])
  have hr : ∀ l : Fin (P.length+1), (columnGraph B.E).Reachable (P.col 0) (P.col l) := by
    refine Fin.induction (.refl _) (fun i hi ↦ ?_)
    by_cases he : P.col i.castSucc = P.col i.succ
    · exact he ▸ hi
    · have hedge : (columnGraph B.E).Adj (P.col i.castSucc) (P.col i.succ) :=
        ⟨he,P.row i,(P.leftUnit i).ne_zero,(P.rightUnit i).ne_zero⟩
      exact hi.trans hedge.reachable
  exact ⟨_,_,ha,hb,hr _⟩

private theorem orientation_from_minimum {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    (B : CutBlocks A M₀ X) (U : Matrix (Fin B.topSize) (Fin 2) ℤ) (V : Matrix (Fin 2) ↥(Xᶜ) ℤ)
    (huv : B.C = U*V) {a b : ↥(Xᶜ)} (ha : V 0 a ≠ 0) (w : (columnGraph B.E).Walk a b)
    (v : Bool) (hg : Gain B.E (V 1) w v)
    (hmin : ∀ {a' b'}, V 0 a' ≠ 0 → V 1 b' ≠ 0 → ∀ w' : (columnGraph B.E).Walk a' b', w.length ≤ w'.length) :
    ColumnExtension B.D (fun i ↦ (signZ v * V 0 a)*U i 0 + U i 1) := by
  have hC (i j) : B.C i j = U i 0 * V 0 j + U i 1 * V 1 j := by rw [huv,Matrix.mul_apply,Fin.sum_univ_two]
  have hb := gain_end w hg
  by_cases hz : w.length=0
  · have he : a=b := by simpa [hz] using w.getVert_length
    subst b
    have hval := (reached_zero B.E (V 1) a v).mp ⟨a,w,hz,hg⟩
    have h := (parent_column B a).sign (signUnit v)
    convert h using 1
    funext i
    change _ = (signUnit v : ℤ)*B.C i a
    rw [val_signUnit,hC,← hval]
    have hsq := sq_unit (signZ_unit v)
    linear_combination -(U i 1)*hsq
  have hp : 0 < w.length := Nat.pos_of_ne_zero hz
  have ha₁ : V 1 a = 0 := by
    by_contra hn
    exact hz (Nat.eq_zero_of_le_zero (hmin ha hn .nil))
  have hb₀ : V 0 b = 0 := by
    by_contra hn
    exact hz (Nat.eq_zero_of_le_zero (hmin hn hb .nil))
  have hE : B.E.IsTotallyUnimodular := B.tu.submatrix Sum.inr Sum.inr
  obtain ⟨d,z,hfirst,hlast,hrel⟩ := gain_trace hE w hg
  let P := walkMinor hE w hp (hmin ha hb) d (fun i ↦ ⟨(hrel i).1,(hrel i).2.1⟩)
  have he := extend_with_trace P z (fun i ↦ (hrel i).2.2) B.D B.C B.tu (by
    intro l h₀ hₙ
    have h₀' : l.val ≠ 0 := fun he ↦ h₀ (Fin.ext he)
    have hₙ' : l.val ≠ w.length := fun he ↦ hₙ (Fin.ext he)
    have hl : l.val ≤ w.length := Nat.le_of_lt_succ l.isLt
    have r : V 0 (w.getVert l) = 0 := by
      by_contra hn
      have ht := hmin hn hb (w.drop l)
      rw [SimpleGraph.Walk.drop_length] at ht
      omega
    have b' : V 1 (w.getVert l) = 0 := by
      by_contra hn
      have ht := hmin ha hn (w.take l)
      rw [SimpleGraph.Walk.take_length] at ht
      omega
    ext i
    change B.C i (w.getVert l) = 0
    simp [hC,r,b'])
  convert he using 1
  funext i
  change _ = (z 0 : ℤ)*B.C i (w.getVert 0) + (z (Fin.last _) : ℤ)*B.C i (w.getVert w.length)
  rw [hfirst,hlast,w.getVert_zero,w.getVert_length,hC,hC,ha₁,hb₀]
  have hsq := sq_unit (hlast ▸ (z (Fin.last _)).isUnit : IsUnit (V 1 b))
  linear_combination -(U i 1)*hsq

private def candidates (y : Blocks) := (List.range (ny y)).flatMap (fun j ↦ [(j,false),(j,true)])
private def accepted (y : Blocks) (n : ℕ) (p : ℕ × Bool) :=
  nonzero (coord y false p.1) && bitAt (levels y n) p.1 p.2
private def atDepth (y : Blocks) (n : ℕ) := (candidates y).any (accepted y n)
private def depth (y : Blocks) := select (List.range (ny y+1)) (atDepth y)
private def selected (y : Blocks) := select (candidates y) (accepted y (depth y))
private def orientCell (b : Bool) (c : Cell) := pack (signZ b * val c)
private def orientation (y : Blocks) := orientCell (selected y).2 (coord y false (selected y).1)

@[fun_prop] private theorem fast_candidates : Fast candidates := by unfold candidates; fun_prop
@[fun_prop] private theorem fast_accepted {α} [Wire α] {y : α → Blocks} {n : α → ℕ} {p : α → ℕ × Bool}
    (hy : Fast y) (hn : Fast n) (hp : Fast p) : Fast (fun x ↦ accepted (y x) (n x) (p x)) := by
  unfold accepted bitAt; fun_prop
@[fun_prop] private theorem fast_atDepth {α} [Wire α] {y : α → Blocks} {n : α → ℕ} (hy : Fast y) (hn : Fast n) :
    Fast (fun x ↦ atDepth (y x) (n x)) := by unfold atDepth; apply fast_any <;> fun_prop
@[fun_prop] private theorem fast_depth : Fast depth := by unfold depth; apply fast_select <;> fun_prop
@[fun_prop] private theorem fast_selected : Fast selected := by unfold selected; apply fast_select <;> fun_prop
@[fun_prop] private theorem fast_orientation : Fast orientation := by
  apply fast_comp (g := fun y ↦ ((selected y).2,coord y false (selected y).1))
    (finite_fast (fun p : Bool × Cell ↦ orientCell p.1 p.2))
  fun_prop

private theorem candidates_mem {y : Blocks} {p : ℕ × Bool} : p ∈ candidates y ↔ p.1 < ny y := by
  rcases p with ⟨j,b⟩
  cases b <;> simp [candidates]

private theorem select_minimum {n : ℕ} {f : ℕ → Bool} (h : ∃ i ∈ List.range n, f i=true) :
    ∀ i < n, f i=true → select (List.range n) f ≤ i := by
  obtain ⟨k,hk,hf⟩ := h
  have hm : k ∈ (List.range n).filter f := List.mem_filter.mpr ⟨hk,hf⟩
  intro i hi hx
  have ht : i ∈ (List.range n).filter f := List.mem_filter.mpr ⟨List.mem_range.mpr hi,hx⟩
  cases hL : (List.range n).filter f with
  | nil => rw [hL] at hm; contradiction
  | cons a l =>
    have hp := (List.pairwise_lt_range (n := n)).sublist (show ((List.range n).filter f).Sublist (List.range n) from List.filter_sublist)
    rw [hL,List.pairwise_cons] at hp
    rw [hL,List.mem_cons] at ht
    change ((List.range n).filter f).headD 0 ≤ i
    rw [hL]
    exact ht.elim (fun he ↦ he.ge) (fun hi ↦ (hp.1 i hi).le)

private theorem atDepth_iff {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    {y : Blocks} {B : CutBlocks A M₀ X} (hy : Describes y B) {V : Matrix (Fin 2) ↥(Xᶜ) ℤ}
    (hv : ValidCoords y V (ord Xᶜ).toEquiv) (n : ℕ) :
    atDepth y n = true ↔ ∃ (a : ↥(Xᶜ)) (v : Bool), V 0 a ≠ 0 ∧ Reached B.E (V 1) n a v := by
  simp only [atDepth,List.any_eq_true,candidates_mem,accepted,Bool.and_eq_true,nonzero,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,b⟩,hj,hn,hb⟩
    let i : Fin Xᶜ.card := ⟨j,hy.ny_eq ▸ hj⟩
    exact ⟨ord Xᶜ i,b,(hv false i) ▸ hn,(level_correct hy hv n i b).mp hb⟩
  · rintro ⟨a,b,ha,hb⟩
    obtain ⟨i,rfl⟩ := (ord Xᶜ).surjective a
    exact ⟨(i,b),by rw [hy.ny_eq]; exact i.isLt,(hv false i) ▸ ha,(level_correct hy hv n i b).mpr hb⟩

private theorem orientation_correct {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    {y : Blocks} {B : CutBlocks A M₀ X} (hy : Describes y B) (ground : M₀.E = Set.univ)
    {S : Set (Set (Fin m))} (hvirt : VirtualSeparators M₀ S) (hsep : ThreeSeparation M₀ S X)
    {U : Matrix (Fin B.topSize) (Fin 2) ℤ} {V : Matrix (Fin 2) ↥(Xᶜ) ℤ}
    (huv : B.C = U*V) (hV : V.IsTotallyUnimodular) (hv : ValidCoords y V (ord Xᶜ).toEquiv) :
    ∃ a : ℤˣ, val (orientation y) = a ∧ ColumnExtension B.D (fun i ↦ (a : ℤ)*U i 0 + U i 1) := by
  classical
  have hE : B.E.IsTotallyUnimodular := B.tu.submatrix Sum.inr Sum.inr
  have existsD : ∃ n ∈ List.range (ny y+1), atDepth y n = true := by
    obtain ⟨a,b,ha,hb,⟨w⟩⟩ := colors_reachable B ground hvirt hsep U V huv
    let path := w.toPath
    obtain ⟨u,hu⟩ := walk_gains hE (term := V 1) path.val (tu_entry_unit hV hb)
    refine ⟨path.val.length,List.mem_range.mpr ?_,(atDepth_iff hy hv _).mpr ⟨a,u,ha,b,path.val,rfl,hu⟩⟩
    have hp := path.property.length_lt_natCard
    rw [hy.ny_eq]
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hp
    omega
  have hdepth := select_good _ _ existsD
  change depth y ∈ List.range (ny y+1) ∧ atDepth y (depth y)=true at hdepth
  have minimum (n) (hn : atDepth y n=true) : depth y ≤ n := by
    by_cases h : n<ny y+1
    · exact select_minimum existsD n h hn
    · have := List.mem_range.mp hdepth.1; omega
  have hsel := select_good (candidates y) (accepted y (depth y)) (List.any_eq_true.mp hdepth.2)
  change selected y ∈ candidates y ∧ accepted y (depth y) (selected y)=true at hsel
  let k : Fin Xᶜ.card := ⟨(selected y).1,hy.ny_eq ▸ candidates_mem.mp hsel.1⟩
  let a := ord Xᶜ k
  let v := (selected y).2
  have h : nonzero (coord y false k) = true ∧ bitAt (levels y (depth y)) k v = true := by
    simpa only [accepted,Bool.and_eq_true,k,v] using hsel.2
  have hv0 : val (coord y false k) = V 0 a := hv false k
  have ha : V 0 a ≠ 0 := hv0 ▸ (of_decide_eq_true h.1 : val (coord y false k) ≠ 0)
  obtain ⟨b,w,hw,hg⟩ := (level_correct hy hv _ k v).mp h.2
  have hor := orientation_from_minimum B U V huv ha w v hg (by
    intro a' b' ha' hb' w'
    obtain ⟨u,hu⟩ := walk_gains hE (term := V 1) w' (tu_entry_unit hV hb')
    rw [hw]
    exact minimum _ ((atDepth_iff hy hv _).mpr ⟨a',u,ha',b',w',rfl,hu⟩))
  have hunit := (signZ_unit v).mul (tu_entry_unit hV ha)
  refine ⟨hunit.unit,?_,?_⟩
  · change val (pack (signZ v * val (coord y false k))) = _
    rw [hv0,hunit.unit_spec]
    apply val_pack
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [Polyhedra.Ternary,h]
  · simpa only [hunit.unit_spec] using hor

private theorem val_mul (a b : Cell) : val (mulCell a b) = val a * val b := by
  rcases a with ⟨a,b'⟩; rcases b with ⟨c,d⟩
  cases a <;> cases b' <;> cases c <;> cases d <;> decide

private def thirdCell (u v : Cell) := pack (-val u - val v)
@[fun_prop] private theorem fast_thirdCell {α} [Wire α] {u v : α → Cell} (hu : Fast u) (hv : Fast v) :
    Fast (fun x ↦ thirdCell (u x) (v x)) := fast_comp (g := fun x ↦ (u x,v x))
      (finite_fast (fun p : Cell × Cell ↦ thirdCell p.1 p.2)) (fast_pair hu hv)

private def fresh3 (u v : Cell) (j : ℕ) := if j=0 then u else if j=1 then v else thirdCell u v
private def triCell (i j : ℕ) : Cell := if j=2 then pack (-1) else if i=j then pack 1 else pack 0

private def threeGrids (y : Blocks) : Grid × Grid :=
  let c := twoRef y
  let a := orientation y
  let left i := fresh3 (mulCell a (cell (cgrid y) i c.1.2)) (cell (cgrid y) i c.2.2)
  let right i j := if i=0 then mulCell a (coord y false j) else coord y true j
  (makeRows (top y) (nx y) 3 (cell (dgrid y)) left,
    makeRows 2 (ny y) 3 right triCell ++ makeRows (bot y) (ny y) 3 (cell (egrid y)) (fun _ _ ↦ pack 0))

private theorem fast_threeGrids : Fast threeGrids := by
  unfold threeGrids
  apply fast_pair
  · apply fast_makeRows <;> first | fun_prop | unfold fresh3; fun_prop
  · apply fast_append <;> apply fast_makeRows <;> first | fun_prop | unfold triCell; fun_prop

private theorem fresh_correct {X : Finset (Fin m)} {D : Matrix (Fin p) ↥X ℤ} {U : Matrix (Fin p) (Fin 2) ℤ}
    (ht : (leftBlock D U triangleMatrix).matrix.IsTotallyUnimodular)
    (i : Fin p) (j : Fin 3) (u v : Cell) (hu : val u = U i 0) (hv : val v = U i 1) :
    val (fresh3 u v j.val) = (U * triangleMatrix) i j := by
  have he : Polyhedra.Ternary ((U * triangleMatrix) i j) := ternary_of_tu ht i (.inr j)
  fin_cases j <;> simp [fresh3,Matrix.mul_apply,Fin.sum_univ_two,triangleMatrix,hu,hv] at he ⊢
  change val (pack (-val u-val v)) = _
  rw [hu,hv]
  simpa [sub_eq_add_neg] using val_pack he

private theorem tri_correct (i : Fin 2) (j : Fin 3) : val (triCell i j) = triangleMatrix i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem grids_three {A : Matrix (Fin r) (Fin m) ℤ} {M₀ : Matroid (Fin m)} {X : Finset (Fin m)}
    (hA : FullRowRankTU A) (hM : RepresentsAll A M₀) {S : Set (Set (Fin m))}
    (hvirt : VirtualSeparators M₀ S) (hs : ThreeSeparation M₀ S X) :
    let out := threeGrids (blocks (IO.packet A X))
    ∃ (L : Factor X 3) (R : Factor Xᶜ 3), asRows out.1 = factorRows L ∧ asRows out.2 = factorRows R ∧
      FullRowRankTU L.matrix ∧ FullRowRankTU R.matrix ∧ LabelledSum 3 M₀ L R ∧ PositiveTriangle L ∧
      PositiveTriangle R ∧ KernelGluing A L R (fun a b ↦ tracePartial a + tracePartial b = 0) := by
  classical
  let y := blocks (IO.packet A X)
  let B := blocksFromTableau hA hM (effectiveTableau A X hA hM)
  have hy : Describes y B := normalized_blocks hA hM
  have hc : BinaryMatroids.connectivity M₀ X = 2 := by have := hs.2.2.2.1.2; omega
  have hC : B.C.IsTotallyUnimodular := B.tu.submatrix Sum.inl Sum.inr
  obtain ⟨p,c,href,hd⟩ := two_ref_good hy hc
  let sel := ord Xᶜ ∘ c
  let U := B.C.submatrix id sel
  let V := (B.C.submatrix p sel)⁻¹ * B.C.submatrix p id
  obtain ⟨huv,hV,_⟩ := coords_for_minor B.C hC (B.cutRank.trans hc) p sel hd
  have valid : ValidCoords y V (ord Xᶜ).toEquiv := by
    intro b j
    unfold coord
    rw [href]
    exact coordinate_good hy p c V hV hd huv j b
  obtain ⟨a,ha,hext⟩ := orientation_correct hy hM.1 hvirt hs huv hV valid
  let t : Fin 2 → ℤˣ := ![a,1]
  let U' := signedColumns U t
  let V' := signedRows V t
  have hprod : B.C = U'*V' := huv.trans (signedProduct U V t).symm
  have hminor : IsUnit (U'.submatrix p id).det := signed_minor U p t hd
  have hl : (leftBlock B.D U' triangleMatrix).matrix.IsTotallyUnimodular :=
    oriented_left B sel a 1 (by simpa [U] using hext)
  have hr := rightBlock_tu_of_rows B U' V' p hminor hprod
    (fun v ↦ all_right_directions B hM.1 hvirt hs U' V' hprod hl v)
  have heY : M₀.E \ (X : Set _) = (Xᶜ : Finset _) := by ext; simp [hM.1]
  have hsz := hs.2.2.2.2
  have hcard : 4 ≤ X.card ∧ 4 ≤ Xᶜ.card := by
    simpa only [heY,Set.ncard_coe_finset] using And.intro hsz.1 hsz.2.1
  have all := three_factors_of_interface hA hM B hc hcard U' V' p hminor hprod hl hr
  refine ⟨_,_,?_,?_,all⟩
  · change asRows (threeGrids y).1 = factorRows (leftBlock B.D U' triangleMatrix)
    simp only [threeGrids,hy.top_eq,hy.nx_eq,href,refVal]
    unfold factorRows leftBlock
    apply makeRows_eq _ _ _ _ _ (fun i j ↦ B.D i (ord X j)) (U'*triangleMatrix)
    · exact hy.left
    · intro i j
      apply fresh_correct hl
      · simp [val_mul,ha,hy.mixed,U',U,t,sel,signedColumns,mul_comm]
      · simp [hy.mixed,U',U,t,sel,signedColumns]
  · change asRows (threeGrids y).2 = factorRows (rightBlock V' B.E triangleMatrix)
    rw [factorRows_right]
    simp only [threeGrids,hy.ny_eq,hy.bot_eq,asRows,List.map_append]
    congr 1
    · apply makeRows_eq _ _ _ _ _ (fun i j ↦ V' i (ord Xᶜ j)) triangleMatrix
      · intro i j
        have h₀ := valid false j
        have h₁ := valid true j
        change val (coord y false j) = V 0 (ord Xᶜ j) at h₀
        change val (coord y true j) = V 1 (ord Xᶜ j) at h₁
        fin_cases i <;> simp [val_mul,h₀,h₁,ha,V',t,signedRows,mul_comm]
      · exact tri_correct
    · apply makeRows_eq _ _ _ _ _ (fun i j ↦ B.E i (ord Xᶜ j)) 0
      · exact hy.right
      · intro i l; rfl

end Algorithm

end GroupOptimization.SignedSums
