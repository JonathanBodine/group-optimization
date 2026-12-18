import GroupOptimization.Statements.BinaryMatroids
import GroupOptimization.TU.Basic
import Mathlib.Combinatorics.Matroid.IndepAxioms

namespace GroupOptimization.BinaryMatroids

open Matrix Set
open scoped BigOperators

variable {α K : Type} [Fintype α]

section Columns

variable [Field K] {r : ℕ} {A : Matrix (Fin r) α K}

theorem finrank_columns_of_indep {X : Set α} (h : LinearIndepOn K A.col X) :
    Module.finrank K (Submodule.span K (A.col '' X)) = X.ncard := by
  rw [finrank_span_set_eq_ncard h.id_image, h.injOn.ncard_image]

private theorem augment_columns {I J : Set α}
    (hI : LinearIndepOn K A.col I) (hJ : LinearIndepOn K A.col J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ LinearIndepOn K A.col (insert e I) := by
  by_contra! hn
  have hle : Submodule.span K (A.col '' J) ≤ Submodule.span K (A.col '' I) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    exact hI.mem_span_iff.mpr fun hi ↦ by by_contra h; exact hn e he h hi
  have := Submodule.finrank_mono hle
  rw [finrank_columns_of_indep hI, finrank_columns_of_indep hJ] at this
  omega

theorem exists_column_matroid (A : Matrix (Fin r) α K) (E : Set α) :
    ∃! M : Matroid α, M.E = E ∧ Represents A M := by
  let S := IndepMatroid.ofFinite E.toFinite (fun X ↦ X ⊆ E ∧ LinearIndepOn K A.col X)
    ⟨empty_subset _, linearIndepOn_empty K A.col⟩
    (fun {_ _} h h' ↦ ⟨h'.trans h.1, h.2.mono h'⟩)
    (fun {_ _} hI hJ hlt ↦ by
      obtain ⟨e, he, heI, h⟩ := augment_columns hI.2 hJ.2 hlt
      exact ⟨e, he, heI, insert_subset (hJ.1 he) hI.1, h⟩) (fun {_} h ↦ h.1)
  have hs : Represents A S.matroid := fun X hX ↦ ⟨And.right, And.intro hX⟩
  refine ⟨S.matroid, ⟨rfl, hs⟩, ?_⟩
  rintro N ⟨hE, hN⟩
  apply Matroid.ext_indep (show N.E = E from hE)
  intro X hX
  exact (hN X hX).trans (hs X (show X ⊆ E from hE ▸ hX)).symm

theorem rank_vectors {V : Type} [AddCommGroup V] [Module K V] {v : α → V} {M : Matroid α}
    (h : ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn K v X) {X : Set α} (hX : X ⊆ M.E) :
    rank M X = Module.finrank K (Submodule.span K (v '' X)) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis X hX
  have hi := (h I hI.left_subset_ground).mp hI.indep
  have hs : Submodule.span K (v '' X) = Submodule.span K (v '' I) := by
    apply le_antisymm _ (Submodule.span_mono (image_mono hI.subset))
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    refine hi.mem_span_iff.mpr fun hin ↦ ?_
    have hix := insert_subset he hI.subset
    have heq := hI.eq_of_subset_indep ((h _ (hix.trans hX)).mpr hin) (subset_insert ..) hix
    exact heq ▸ mem_insert e I
  rw [hs, finrank_span_set_eq_ncard hi.id_image, hi.injOn.ncard_image, rank, hI.eRk_eq_encard]
  rfl

theorem rank_columns {M : Matroid α} (h : Represents A M) {X : Set α} (hX : X ⊆ M.E) :
    rank M X = Module.finrank K (Submodule.span K (A.col '' X)) := rank_vectors h hX

theorem columnMatroids : ColumnMatroids α := by
  intro K _ r A
  exact ⟨exists_column_matroid A, fun _ h _ hX ↦ rank_columns h hX⟩

end Columns

theorem cast_rank (M : Matroid α) (X : Set α) : (rank M X : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (M.isRkFinite_set X).eRk_lt_top.ne

theorem rank_submod (M : Matroid α) (X Y : Set α) :
    rank M (X ∪ Y) + rank M (X ∩ Y) ≤ rank M X + rank M Y := by
  rw [← Nat.cast_le (α := ℕ∞)]
  simpa only [Nat.cast_add, cast_rank, add_comm (M.eRk (X ∪ Y))] using
    (show M.eRk (X ∪ Y) + M.eRk (X ∩ Y) ≤ _ from (add_comm ..).trans_le (M.eRk_submod X Y))

theorem rank_dual (M : Matroid α) {X : Set α} (hX : X ⊆ M.E) :
    rank M.dual X + rank M M.E = X.ncard + rank M (M.E \ X) := by
  rw [← Nat.cast_inj (R := ℕ∞)]
  simpa only [Nat.cast_add, cast_rank, Matroid.eRk_ground, X.toFinite.cast_ncard_eq,
    add_comm X.encard] using M.eRk_dual_add_eRank X hX

theorem rankLaws (M : Matroid α) : RankLaws M :=
  ⟨fun X _ Y _ ↦ rank_submod M X Y, fun _ ↦ rank_dual M⟩

theorem rank_ground_le (M : Matroid α) {X : Set α} (hX : X ⊆ M.E) :
    rank M M.E ≤ rank M X + rank M (M.E \ X) := by
  have h := rank_submod M X (M.E \ X)
  rw [union_sdiff_cancel hX] at h
  omega

theorem connectivity_dual (M : Matroid α) {X : Set α} (hX : X ⊆ M.E) :
    connectivity M.dual X = connectivity M X := by
  have h₁ := rank_dual M hX
  have h₂ := rank_dual M (X := M.E \ X) sdiff_subset
  have h₃ := rank_dual M (X := M.E) Subset.rfl
  have hc := ncard_sdiff_add_ncard_of_subset hX
  rw [sdiff_sdiff_cancel_left hX] at h₂
  have h0 : rank M ∅ = 0 := by simp [rank]
  rw [sdiff_self, h0, Nat.add_zero] at h₃
  simp only [connectivity, Matroid.dual_ground]
  change rank M.dual M.E + rank M M.E = M.E.ncard at h₃
  omega

theorem connectivityLaws (M : Matroid α) : ConnectivityLaws M := by
  intro X hX
  refine ⟨by simp [connectivity, sdiff_sdiff_cancel_left hX, add_comm], connectivity_dual M hX, ?_⟩
  intro Y hY
  have h₁ := rank_submod M X Y
  have h₂ := rank_submod M (M.E \ X) (M.E \ Y)
  have hu : M.E \ (X ∪ Y) = (M.E \ X) ∩ (M.E \ Y) := by ext; simp; tauto
  rw [← sdiff_inter, ← hu] at h₂
  have h₃ := rank_ground_le M (union_subset hX hY)
  have h₄ := rank_ground_le M (inter_subset_left.trans hX : X ∩ Y ⊆ _)
  simp only [connectivity]
  omega

theorem rank_mono (M : Matroid α) {A B : Set α} (hab : A ⊆ B) :
    rank M A ≤ rank M B := by
  rw [← Nat.cast_le (α := ℕ∞), cast_rank, cast_rank]
  exact M.eRk_mono hab

theorem rank_delete (M : Matroid α) {D X : Set α} (hX : X ⊆ M.E \ D) :
    rank (M.delete D) X = rank M X :=
  congrArg ENat.toNat (M.restrict_eRk_eq hX)

theorem rank_contract (M : Matroid α) {C X : Set α} (hC : C ⊆ M.E) (hX : X ⊆ M.E \ C) :
    rank (M.contract C) X + rank M C = rank M (X ∪ C) := by
  have he : (M.dual.delete C).E = M.E \ C := rfl
  have h₁ := rank_dual (M.dual.delete C) (X := X) (he.symm ▸ hX)
  rw [Matroid.dual_delete_dual, he, rank_delete M.dual (D := C) (X := M.E \ C) (by exact Subset.rfl),
    rank_delete M.dual (D := C) (X := (M.E \ C) \ X) (by exact sdiff_subset)] at h₁
  have h₂ := rank_dual M (X := M.E \ C) sdiff_subset
  have h₃ := rank_dual M (X := (M.E \ C) \ X) (sdiff_subset.trans sdiff_subset)
  rw [sdiff_sdiff_cancel_left hC] at h₂
  have hs : M.E \ ((M.E \ C) \ X) = X ∪ C := by
    ext e
    specialize @hX e
    specialize @hC e
    simp only [mem_sdiff, mem_union] at *
    tauto
  rw [hs] at h₃
  have hcard := ncard_sdiff_add_ncard_of_subset hX
  omega

private noncomputable def localConnectivity (M : Matroid α) (A B : Set α) :=
  rank M A + rank M B - rank M (A ∪ B)

private theorem local_mono_left (M : Matroid α) {A X : Set α} (B : Set α) (h : A ⊆ X) :
    localConnectivity M A B ≤ localConnectivity M X B := by
  have hs := rank_submod M X (A ∪ B)
  rw [← union_assoc, union_eq_self_of_subset_right h] at hs
  have hm := rank_mono M (subset_inter h (subset_union_left : A ⊆ A ∪ B))
  unfold localConnectivity
  omega

private theorem local_comm (M : Matroid α) (A B : Set α) :
    localConnectivity M A B = localConnectivity M B A := by
  simp only [localConnectivity, add_comm, union_comm]

theorem connectivity_delete_le (M : Matroid α) (D : Set α) {X : Set α} (hX : X ⊆ M.E) :
    connectivity (M.delete D) (X ∩ (M.delete D).E) ≤ connectivity M X := by
  let E := (M.delete D).E
  let U := X ∩ E
  let V := E \ U
  have hu : U ⊆ E := inter_subset_right
  have hv : V ⊆ M.E \ X := by
    rintro e ⟨he, hn⟩
    exact ⟨he.1, fun hx ↦ hn ⟨hx, he⟩⟩
  calc
    connectivity (M.delete D) U = localConnectivity M U V := by
      change rank (M.delete D) U + rank (M.delete D) V - rank (M.delete D) E =
        rank M U + rank M V - rank M (U ∪ (E \ U))
      rw [rank_delete M hu, rank_delete M (show V ⊆ E from sdiff_subset),
        rank_delete M (show E ⊆ E from Subset.rfl), union_sdiff_cancel hu]
    _ ≤ localConnectivity M X V := local_mono_left M V inter_subset_left
    _ = localConnectivity M V X := local_comm ..
    _ ≤ localConnectivity M (M.E \ X) X := local_mono_left M X hv
    _ = connectivity M X := by rw [local_comm]; simp [connectivity, localConnectivity, union_sdiff_cancel hX]

theorem minorLaws (M : Matroid α) : MinorLaws M := by
  refine ⟨fun _ _ _ ↦ rank_delete M, fun _ hC _ ↦ rank_contract M hC, ?_⟩
  intro N hN X hX
  obtain ⟨C, D, rfl⟩ := hN
  let P := M.contract C
  have hp : X ∩ P.E ⊆ P.E := inter_subset_right
  have hd := connectivity_delete_le P D hp
  have he : (X ∩ P.E) ∩ (P.delete D).E = X ∩ (P.delete D).E := by
    rw [inter_assoc, inter_eq_self_of_subset_right (show (P.delete D).E ⊆ P.E from sdiff_subset)]
  rw [he] at hd
  apply hd.trans
  rw [← connectivity_dual P hp, ← connectivity_dual M hX]
  change connectivity (M.contract C).dual (X ∩ (M.dual.delete C).E) ≤ connectivity M.dual X
  rw [Matroid.dual_contract]
  exact connectivity_delete_le M.dual C hX

section Reduction

/-- Independent columns admit a square nonsingular restriction indexed by those columns. -/
theorem independent_iff_square {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Field K] (A : Matrix I J K) :
    LinearIndependent K A.col ↔ ∃ f : J → I, (A.submatrix f id).det ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨ι, g, hg, hspan, hlin⟩ := exists_linearIndependent' K A.row
    letI := Fintype.ofFinite I
    letI : Finite ι := Finite.of_injective g hg
    letI := Fintype.ofFinite ι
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

theorem tu_indep_iff {I J : Type} [Finite I] [Fintype J] (A : Matrix I J ℤ)
    (hA : Polyhedra.TotallyUnimodular A) :
    LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col ↔
      LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).col := by
  classical
  rw [independent_iff_square, independent_iff_square]
  apply exists_congr
  intro f
  let B := A.submatrix f id
  change ((Int.castRingHom ℚ).mapMatrix B).det ≠ 0 ↔
    ((Int.castRingHom (ZMod 2)).mapMatrix B).det ≠ 0
  rw [← RingHom.map_det, ← RingHom.map_det]
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype A).mp hA J f id
  change (s : ℤ) = B.det at hs
  rw [← hs]
  cases s <;> decide

theorem tuReduction : TUReduction α := by
  intro r A hA M
  have h (X : Set α) : LinearIndepOn ℚ (A.map (fun z ↦ (z : ℚ))).col X ↔
      LinearIndepOn (ZMod 2) (A.map (fun z ↦ (z : ZMod 2))).col X := by
    classical
    exact tu_indep_iff (A.submatrix id ((↑) : X → α)) (hA.submatrix id ((↑) : X → α))
  exact ⟨fun hq X hX ↦ (hq X hX).trans (h X), fun hb X hX ↦ (hb X hX).trans (h X).symm⟩

theorem regular_binary {M : Matroid α} (hM : Regular M) : Binary M := by
  obtain ⟨r, A, hA, h⟩ := hM
  exact ⟨r, _, (tuReduction r A hA M).mp h⟩

end Reduction

section Representations

variable {M : Matroid α} {r : ℕ} {C I X : Set α}

theorem represents_delete [Field K] {A : Matrix (Fin r) α K} (hA : Represents A M)
    (D : Set α) : Represents A (M.delete D) := by
  intro X hX
  obtain ⟨he, hd⟩ := subset_sdiff.mp hX
  rw [Matroid.delete_indep_iff, and_iff_left hd]
  exact hA X he

theorem contract_quotient [Field K] {A : Matrix (Fin r) α K} (hA : Represents A M)
    (hI : M.IsBasis I C) (hX : X ⊆ (M.contract C).E) :
    (M.contract C).Indep X ↔ LinearIndepOn K ((Submodule.span K (A.col '' I)).mkQ ∘ A.col) X := by
  obtain ⟨he, hd⟩ := subset_sdiff.mp hX
  have hi := (hA I hI.left_subset_ground).mp hI.indep
  rw [hI.contract_indep_iff, and_iff_left hd.symm, union_comm,
    hA _ (union_subset hI.left_subset_ground he), hi.quotient_iff_union (hd.symm.mono_left hI.subset)]

/-- Realize a vector family in a finite-dimensional space by a matrix with numbered rows. -/
theorem binary_of_vectors {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (v : α → V)
    (h : ∀ X ⊆ M.E, M.Indep X ↔ LinearIndepOn (ZMod 2) v X) : Binary M := by
  let b := (Module.finBasis (ZMod 2) V).equivFun
  refine ⟨_, fun i j ↦ b (v j) i, fun X hX ↦ (h X hX).trans ?_⟩
  exact (b.toLinearMap.linearIndepOn_iff_of_injOn b.injective.injOn).symm

theorem binary_contract (hM : Binary M) (hC : C ⊆ M.E) : Binary (M.contract C) := by
  obtain ⟨r, A, hA⟩ := hM
  obtain ⟨I, hI⟩ := M.exists_isBasis C hC
  exact binary_of_vectors _ (fun _ ↦ contract_quotient hA hI)

theorem regular_contract (hM : Regular M) (hC : C ⊆ M.E) : Regular (M.contract C) := by
  classical
  obtain ⟨r, A, hA, h⟩ := hM
  obtain ⟨I, hI⟩ := M.exists_isBasis C hC
  let φ := Int.castRingHom ℚ
  let P := A.submatrix id ((↑) : I → α)
  have hi : LinearIndependent ℚ (P.map φ).col := (h I hI.left_subset_ground).mp hI.indep
  obtain ⟨f, hf⟩ := (independent_iff_square _).mp hi
  let B := P.submatrix f id
  let H := A.submatrix f id
  have hdet : φ B.det ≠ 0 := by rw [φ.map_det]; exact hf
  have ht := (isTotallyUnimodular_iff_fintype _).mp hA I f ((↑) : I → α)
  change B.det ∈ Set.range SignType.cast at ht
  rw [Polyhedra.sign_iff_abs_le, abs_le] at ht
  have hn : B.det ≠ 0 := fun h ↦ hdet (h ▸ φ.map_zero)
  have hu : IsUnit B.det := Int.isUnit_iff.mpr (by omega)
  let D := A - P * B⁻¹ * H
  have htu : Polyhedra.TotallyUnimodular D := by
    apply Polyhedra.tu_schur B H P A _ hu
    have heq : fromBlocks B H P A = A.submatrix (Sum.elim f id) (Sum.elim ((↑) : I → α) id) := by
      ext (i | i) (j | j) <;> rfl
    exact heq ▸ hA.submatrix _ _
  let S := Submodule.span ℚ ((A.map φ).col '' I)
  let T : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    LinearMap.id - (P.map φ).mulVecLin ∘ₗ ((B⁻¹).map φ).mulVecLin ∘ₗ LinearMap.funLeft ℚ ℚ f
  have hcol (e : α) : (D.map φ).col e = T ((A.map φ).col e) := by
    change (D.map φ).col e = (A.map φ).col e - (P.map φ) *ᵥ (((B⁻¹).map φ) *ᵥ (H.map φ).col e)
    rw [mulVec_mulVec, ← col_mul_eq_mulVec_col, ← Matrix.map_mul (f := φ), ← Matrix.map_mul (f := φ)]
    ext i
    exact map_sub φ _ _
  have hrange : LinearMap.range (P.map φ).mulVecLin = S := by
    rw [range_mulVecLin]
    congr 1
    exact (image_eq_range (A.map φ).col I).symm
  have hker : LinearMap.ker T = S := by
    rw [← hrange]
    apply le_antisymm
    · intro x hx
      change x - (P.map φ) *ᵥ (((B⁻¹).map φ) *ᵥ (x ∘ f)) = 0 at hx
      exact ⟨_, (sub_eq_zero.mp hx).symm⟩
    · rintro _ ⟨u, rfl⟩
      change (P.map φ) *ᵥ u - (P.map φ) *ᵥ (((B⁻¹).map φ) *ᵥ ((B.map φ) *ᵥ u)) = 0
      rw [mulVec_mulVec u ((B⁻¹).map φ) (B.map φ), ← Matrix.map_mul (f := φ), nonsing_inv_mul B hu, Matrix.map_one _ φ.map_zero φ.map_one, one_mulVec, sub_self]
  let U := S.liftQ T hker.ge
  have hinj : Function.Injective U := LinearMap.ker_eq_bot.mp (S.ker_liftQ_eq_bot T hker.ge hker.le)
  refine ⟨r, D, htu, ?_⟩
  intro X hX
  rw [contract_quotient h hI hX]
  change LinearIndepOn ℚ (S.mkQ ∘ (A.map φ).col) X ↔ LinearIndepOn ℚ (D.map φ).col X
  rw [show (D.map φ).col = U ∘ S.mkQ ∘ (A.map φ).col from funext hcol]
  exact (U.linearIndepOn_iff_of_injOn hinj.injOn).symm

theorem binary_minor (hM : Binary M) {N : Matroid α} (hN : N.IsMinor M) : Binary N := by
  obtain ⟨C, D, hC, _, _, rfl⟩ := hN.exists_eq_contract_delete_disjoint
  obtain ⟨r, A, hA⟩ := binary_contract hM hC
  exact ⟨r, A, represents_delete hA D⟩

theorem regular_minor (hM : Regular M) {N : Matroid α} (hN : N.IsMinor M) : Regular N := by
  obtain ⟨C, D, hC, _, _, rfl⟩ := hN.exists_eq_contract_delete_disjoint
  obtain ⟨r, A, hA, h⟩ := regular_contract hM hC
  exact ⟨r, A, hA, represents_delete h D⟩

end Representations

section Dual

open Submodule Module

variable [Field K] {r : ℕ}

theorem dim_sup_ker {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (U : Submodule K V) (p : V →ₗ[K] W) :
    finrank K (U ⊔ LinearMap.ker p : Submodule K V) = finrank K (U.map p) + finrank K (LinearMap.ker p) := by
  let S := U ⊔ LinearMap.ker p
  have h := (p.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← Submodule.finrank_map_subtype_eq S] at h
  have hmap : S.map p = U.map p := by
    have hk : (LinearMap.ker p).map p = ⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    simp [S, Submodule.map_sup, hk]
  have hker : (LinearMap.ker (p.domRestrict S)).map S.subtype = LinearMap.ker p := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, (show LinearMap.ker p ≤ S from le_sup_right) hx⟩, hx, rfl⟩
  rw [hmap, hker] at h
  exact h.symm

private def dualCols [DecidableEq α] (A : Matrix (Fin r) α K) : Matrix α (Fin r ⊕ α) K :=
  A.transpose.fromCols 1

private def augmented (r : ℕ) (Z : Set α) : Set (Fin r ⊕ α) := range Sum.inl ∪ Sum.inr '' Z

private theorem dualCols_dim [DecidableEq α] (A : Matrix (Fin r) α K) (Z : Set α) :
    finrank K (span K ((dualCols A).col '' augmented r Z)) =
      Z.ncard + finrank K (span K (A.col '' Zᶜ)) := by
  classical
  let U := span K (range A.row)
  let p := LinearMap.funLeft K K ((↑) : ↥(Zᶜ : Set α) → α)
  let B := A.submatrix id ((↑) : ↥(Zᶜ : Set α) → α)
  have hk : LinearMap.ker p = Pi.spanSubset K Z := by
    ext x
    rw [Pi.mem_spanSubset_iff, LinearMap.mem_ker, funext_iff]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h _ i.2⟩
  have hm : U.map p = span K (range B.row) := by
    rw [show U = span K (range A.row) from rfl, Submodule.map_span, ← range_comp]
    rfl
  have he : span K ((dualCols A).col '' augmented r Z) = U ⊔ LinearMap.ker p := by
    rw [hk, augmented, image_union, Submodule.span_union, ← range_comp, image_image]
    congr 1
    change span K ((fun j ↦ (dualCols A).col (Sum.inr j)) '' Z) = Pi.spanSubset K Z
    congr 2
    ext j i
    simp [dualCols, Matrix.col, Pi.spanSubset, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [he, dim_sup_ker, hm, hk, Pi.dim_spanSubset, ← B.rank_eq_finrank_span_row,
    B.rank_eq_finrank_span_cols, image_eq_range A.col Zᶜ, add_comm]
  rfl

theorem indep_iff_rank {M : Matroid α} {X : Set α} : M.Indep X ↔ rank M X = X.ncard := by
  rw [Matroid.indep_iff_eRk_eq_encard, ← Nat.cast_inj (R := ℕ∞), cast_rank, X.toFinite.cast_ncard_eq]

private theorem dual_as_contraction [DecidableEq α] {A : Matrix (Fin r) α K} {M : Matroid α}
    (hA : Represents A M) {N : Matroid (Fin r ⊕ α)} (hE : N.E = univ)
    (hN : ∀ X ⊆ N.E, N.Indep X ↔ LinearIndepOn K (dualCols A).col X) {X : Set α} (hX : X ⊆ M.E) :
    M.dual.Indep X ↔ (N.contract (augmented r M.Eᶜ)).Indep (Sum.inr '' X) := by
  classical
  let C := augmented r M.Eᶜ
  have hNX : Sum.inr '' X ⊆ N.E \ C := by
    rintro _ ⟨j, hj, rfl⟩
    simp [C, augmented, hE, hX hj]
  have hc := rank_contract N (C := C) (by rw [hE]; apply subset_univ) hNX
  have hun : Sum.inr '' X ∪ C = augmented r (M.Eᶜ ∪ X) := by
    simp only [C, augmented, image_union]
    ac_rfl
  have hd (Z : Set α) := (rank_vectors hN (X := augmented r Z) (hE.symm ▸ subset_univ _)).trans (dualCols_dim A Z)
  rw [hun, hd, show C = augmented r M.Eᶜ from rfl, hd, compl_compl,
      ncard_union_eq (disjoint_compl_left.mono_right hX)] at hc
  have hs : (M.Eᶜ ∪ X)ᶜ = M.E \ X := by ext; simp
  rw [hs, ← rank_columns hA (X := M.E) Subset.rfl, ← rank_columns hA sdiff_subset] at hc
  have hdual := rank_dual M hX
  rw [indep_iff_rank, indep_iff_rank, Sum.inr_injective.injOn.ncard_image]
  omega

private noncomputable def numberedRows {I J R : Type} [Fintype I] (A : Matrix I J R) :
    Matrix (Fin (Fintype.card I)) J R := A.submatrix (Fintype.equivFin I).symm id

private theorem numbered_indep {I J : Type} [Fintype I] (A : Matrix I J K) (X : Set J) :
    LinearIndepOn K (numberedRows A).col X ↔ LinearIndepOn K A.col X := by
  let e := LinearEquiv.funCongrLeft K K (Fintype.equivFin I).symm
  have he : (numberedRows A).col = e.toLinearMap ∘ A.col := rfl
  rw [he]
  exact e.toLinearMap.linearIndepOn_iff_of_injOn e.injective.injOn

private theorem dual_transfer {F : Type} [Field F] [DecidableEq α] {A : Matrix (Fin r) α K}
    {M : Matroid α} (hA : Represents A M) {N : Matroid (Fin r ⊕ α)} (hE : N.E = univ)
    (hN : Represents (numberedRows (dualCols A)) N) {s : ℕ} {D : Matrix (Fin s) (Fin r ⊕ α) F}
    (hD : Represents D (N.contract (augmented r M.Eᶜ))) :
    Represents (D.submatrix id Sum.inr) M.dual := by
  intro X hX
  have h := dual_as_contraction hA hE (fun Y hY ↦ (hN Y hY).trans (numbered_indep _ _)) hX
  have hs : Sum.inr '' X ⊆ (N.contract (augmented r M.Eᶜ)).E := by
    rintro _ ⟨j, hj, rfl⟩
    simp [Matroid.contract_ground, augmented, hE, (show j ∈ M.E from hX hj)]
  rw [h, hD _ hs]
  exact ⟨fun hi ↦ hi.comp_of_image Sum.inr_injective.injOn, fun hi ↦ hi.image_of_comp Sum.inr D.col⟩

theorem binary_dual {M : Matroid α} (hM : Binary M) : Binary M.dual := by
  classical
  obtain ⟨r, A, hA⟩ := hM
  obtain ⟨N, ⟨hE, hN⟩, _⟩ := exists_column_matroid (numberedRows (dualCols A)) univ
  obtain ⟨s, D, hD⟩ := binary_contract (M := N) ⟨_, _, hN⟩
    (C := augmented r M.Eᶜ) (hE.symm ▸ subset_univ _)
  exact ⟨s, _, dual_transfer hA hE hN hD⟩

theorem regular_dual {M : Matroid α} (hM : Regular M) : Regular M.dual := by
  classical
  obtain ⟨r, A, hA, h⟩ := hM
  let φ := Int.castRingHom ℚ
  let W := numberedRows (A.transpose.fromCols (1 : Matrix α α ℤ))
  have hW : Polyhedra.TotallyUnimodular W := hA.transpose.fromCols_one.submatrix _ _
  have hm : W.map φ = numberedRows (dualCols (A.map φ)) := by
    ext i (j | j)
    · rfl
    · change φ ((1 : Matrix α α ℤ) _ j) = (1 : Matrix α α ℚ) _ j
      simp [Matrix.one_apply, apply_ite φ, φ]
  obtain ⟨N, ⟨hE, hN⟩, _⟩ := exists_column_matroid (W.map φ) univ
  obtain ⟨s, D, htu, hD⟩ := regular_contract (M := N) ⟨_, W, hW, hN⟩
    (C := augmented r M.Eᶜ) (hE.symm ▸ subset_univ _)
  exact ⟨s, D.submatrix id Sum.inr, htu.submatrix _ _, dual_transfer (A := A.map φ) (D := D.map φ) h hE (hm ▸ hN) hD⟩

theorem representationClosure (M : Matroid α) : RepresentationClosure M :=
  ⟨fun h ↦ ⟨binary_dual h, fun _ ↦ binary_minor h⟩,
   fun h ↦ ⟨regular_dual h, fun _ ↦ regular_minor h⟩⟩

end Dual

end GroupOptimization.BinaryMatroids
