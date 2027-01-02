import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.Device.StarSlots

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section Minors

abbrev sharpLayerBound_aux_Matrix := Matrix (Fin 7) (Fin 14) ℤ

/-- Skip zero coefficients in the cofactor expansion. -/
private def sharpLayerBound_aux_term (a b : ℤ) := if a = 0 then 0 else a * b

private theorem sharpLayerBound_aux_term_eq (a b : ℤ) :
    sharpLayerBound_aux_term a b = a * b := by
  unfold sharpLayerBound_aux_term
  split <;> simp_all

private def sharpLayerBound_aux_det1 (M : sharpLayerBound_aux_Matrix) (a : Fin 14) := M 6 a

private theorem sharpLayerBound_aux_correct1 (M : sharpLayerBound_aux_Matrix)
    (J : Fin 1 → Fin 14) :
    (M.submatrix (fun _ ↦ 6) J).det = sharpLayerBound_aux_det1 M (J 0) :=
  det_fin_one _

private def sharpLayerBound_aux_det2 (M : sharpLayerBound_aux_Matrix) (a b : Fin 14) :=
  sharpLayerBound_aux_term (M 5 a) (sharpLayerBound_aux_det1 M b) + (
  sharpLayerBound_aux_term (-M 5 b) (sharpLayerBound_aux_det1 M a))

private theorem sharpLayerBound_aux_correct2 (M : sharpLayerBound_aux_Matrix)
    (J : Fin 2 → Fin 14) :
    (M.submatrix (fun i : Fin 2 ↦ (⟨5 + i.val, by omega⟩ : Fin 7)) J).det =
      sharpLayerBound_aux_det2 M (J 0) (J 1) := by
  have eq : (fun i : Fin 2 ↦ (⟨5 + i.val, by omega⟩ : Fin 7)) ∘ (Fin.succ : Fin 1 → Fin 2) =
      (fun _ ↦ 6) := by funext i; fin_cases i; rfl
  rw [det_succ_row_zero]
  simp only [submatrix_submatrix, eq, sharpLayerBound_aux_correct1, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, submatrix_apply, Fin.val_succ, Fin.val_zero,
    sharpLayerBound_aux_det2, sharpLayerBound_aux_term_eq]
  norm_num

private def sharpLayerBound_aux_det3 (M : sharpLayerBound_aux_Matrix) (a b c : Fin 14) :=
  sharpLayerBound_aux_term (M 4 a) (sharpLayerBound_aux_det2 M b c) + (
  sharpLayerBound_aux_term (-M 4 b) (sharpLayerBound_aux_det2 M a c) + (
  sharpLayerBound_aux_term (M 4 c) (sharpLayerBound_aux_det2 M a b)))

private theorem sharpLayerBound_aux_correct3 (M : sharpLayerBound_aux_Matrix)
    (J : Fin 3 → Fin 14) :
    (M.submatrix (fun i : Fin 3 ↦ (⟨4 + i.val, by omega⟩ : Fin 7)) J).det =
      sharpLayerBound_aux_det3 M (J 0) (J 1) (J 2) := by
  have eq : (fun i : Fin 3 ↦ (⟨4 + i.val, by omega⟩ : Fin 7)) ∘ (Fin.succ : Fin 2 → Fin 3) =
      (fun i : Fin 2 ↦ (⟨5 + i.val, by omega⟩ : Fin 7)) := by funext i; fin_cases i <;> rfl
  rw [det_succ_row_zero]
  simp only [submatrix_submatrix, eq, sharpLayerBound_aux_correct2, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, submatrix_apply, Fin.val_succ, Fin.val_zero,
    sharpLayerBound_aux_det3, sharpLayerBound_aux_term_eq]
  norm_num
  exact Or.inl rfl

private def sharpLayerBound_aux_det4 (M : sharpLayerBound_aux_Matrix) (a b c d : Fin 14) :=
  sharpLayerBound_aux_term (M 3 a) (sharpLayerBound_aux_det3 M b c d) + (
  sharpLayerBound_aux_term (-M 3 b) (sharpLayerBound_aux_det3 M a c d) + (
  sharpLayerBound_aux_term (M 3 c) (sharpLayerBound_aux_det3 M a b d) + (
  sharpLayerBound_aux_term (-M 3 d) (sharpLayerBound_aux_det3 M a b c))))

private theorem sharpLayerBound_aux_correct4 (M : sharpLayerBound_aux_Matrix)
    (J : Fin 4 → Fin 14) :
    (M.submatrix (fun i : Fin 4 ↦ (⟨3 + i.val, by omega⟩ : Fin 7)) J).det =
      sharpLayerBound_aux_det4 M (J 0) (J 1) (J 2) (J 3) := by
  have eq : (fun i : Fin 4 ↦ (⟨3 + i.val, by omega⟩ : Fin 7)) ∘ (Fin.succ : Fin 3 → Fin 4) =
      (fun i : Fin 3 ↦ (⟨4 + i.val, by omega⟩ : Fin 7)) := by funext i; fin_cases i <;> rfl
  rw [det_succ_row_zero]
  simp only [submatrix_submatrix, eq, sharpLayerBound_aux_correct3, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, submatrix_apply, Fin.val_succ, Fin.val_zero,
    sharpLayerBound_aux_det4, sharpLayerBound_aux_term_eq]
  norm_num
  rfl

private def sharpLayerBound_aux_det5 (M : sharpLayerBound_aux_Matrix) (a b c d e : Fin 14) :=
  sharpLayerBound_aux_term (M 2 a) (sharpLayerBound_aux_det4 M b c d e) + (
  sharpLayerBound_aux_term (-M 2 b) (sharpLayerBound_aux_det4 M a c d e) + (
  sharpLayerBound_aux_term (M 2 c) (sharpLayerBound_aux_det4 M a b d e) + (
  sharpLayerBound_aux_term (-M 2 d) (sharpLayerBound_aux_det4 M a b c e) + (
  sharpLayerBound_aux_term (M 2 e) (sharpLayerBound_aux_det4 M a b c d)))))

private theorem sharpLayerBound_aux_correct5 (M : sharpLayerBound_aux_Matrix)
    (J : Fin 5 → Fin 14) :
    (M.submatrix (fun i : Fin 5 ↦ (⟨2 + i.val, by omega⟩ : Fin 7)) J).det =
      sharpLayerBound_aux_det5 M (J 0) (J 1) (J 2) (J 3) (J 4) := by
  have eq : (fun i : Fin 5 ↦ (⟨2 + i.val, by omega⟩ : Fin 7)) ∘ (Fin.succ : Fin 4 → Fin 5) =
      (fun i : Fin 4 ↦ (⟨3 + i.val, by omega⟩ : Fin 7)) := by funext i; fin_cases i <;> rfl
  rw [det_succ_row_zero]
  simp only [submatrix_submatrix, eq, sharpLayerBound_aux_correct4, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, submatrix_apply, Fin.val_succ, Fin.val_zero,
    sharpLayerBound_aux_det5, sharpLayerBound_aux_term_eq]
  norm_num
  rfl

private def sharpLayerBound_aux_det6 (M : sharpLayerBound_aux_Matrix) (a b c d e f : Fin 14) :=
  sharpLayerBound_aux_term (M 1 a) (sharpLayerBound_aux_det5 M b c d e f) + (
  sharpLayerBound_aux_term (-M 1 b) (sharpLayerBound_aux_det5 M a c d e f) + (
  sharpLayerBound_aux_term (M 1 c) (sharpLayerBound_aux_det5 M a b d e f) + (
  sharpLayerBound_aux_term (-M 1 d) (sharpLayerBound_aux_det5 M a b c e f) + (
  sharpLayerBound_aux_term (M 1 e) (sharpLayerBound_aux_det5 M a b c d f) + (
  sharpLayerBound_aux_term (-M 1 f) (sharpLayerBound_aux_det5 M a b c d e))))))

private theorem sharpLayerBound_aux_correct6 (M : sharpLayerBound_aux_Matrix)
    (J : Fin 6 → Fin 14) :
    (M.submatrix (fun i : Fin 6 ↦ (⟨1 + i.val, by omega⟩ : Fin 7)) J).det =
      sharpLayerBound_aux_det6 M (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) := by
  have eq : (fun i : Fin 6 ↦ (⟨1 + i.val, by omega⟩ : Fin 7)) ∘ (Fin.succ : Fin 5 → Fin 6) =
      (fun i : Fin 5 ↦ (⟨2 + i.val, by omega⟩ : Fin 7)) := by funext i; fin_cases i <;> rfl
  rw [det_succ_row_zero]
  simp only [submatrix_submatrix, eq, sharpLayerBound_aux_correct5, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, submatrix_apply, Fin.val_succ, Fin.val_zero,
    sharpLayerBound_aux_det6, sharpLayerBound_aux_term_eq]
  norm_num
  rfl

private def sharpLayerBound_aux_det7 (M : sharpLayerBound_aux_Matrix) (a b c d e f g : Fin 14) :=
  sharpLayerBound_aux_term (M 0 a) (sharpLayerBound_aux_det6 M b c d e f g) + (
  sharpLayerBound_aux_term (-M 0 b) (sharpLayerBound_aux_det6 M a c d e f g) + (
  sharpLayerBound_aux_term (M 0 c) (sharpLayerBound_aux_det6 M a b d e f g) + (
  sharpLayerBound_aux_term (-M 0 d) (sharpLayerBound_aux_det6 M a b c e f g) + (
  sharpLayerBound_aux_term (M 0 e) (sharpLayerBound_aux_det6 M a b c d f g) + (
  sharpLayerBound_aux_term (-M 0 f) (sharpLayerBound_aux_det6 M a b c d e g) + (
  sharpLayerBound_aux_term (M 0 g) (sharpLayerBound_aux_det6 M a b c d e f)))))))

private theorem sharpLayerBound_aux_correct7 (M : sharpLayerBound_aux_Matrix)
    (J : Fin 7 → Fin 14) :
    (M.submatrix id J).det =
      sharpLayerBound_aux_det7 M (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) (J 6) := by
  have eq : id ∘ (Fin.succ : Fin 6 → Fin 7) =
      (fun i : Fin 6 ↦ (⟨1 + i.val, by omega⟩ : Fin 7)) := by funext i; fin_cases i <;> rfl
  rw [det_succ_row_zero]
  simp only [submatrix_submatrix, eq, sharpLayerBound_aux_correct6, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, submatrix_apply, Fin.val_succ, Fin.val_zero,
    sharpLayerBound_aux_det7, sharpLayerBound_aux_term_eq]
  norm_num
  rfl

private def sharpLayerBound_aux_value (M : sharpLayerBound_aux_Matrix) :
    List (Fin 14) → ℕ
  | [a,b,c,d,e,f,g] => (sharpLayerBound_aux_det7 M a b c d e f g).natAbs
  | _ => 0

private theorem sharpLayerBound_aux_value_eq (M : sharpLayerBound_aux_Matrix)
    (J : Fin 7 → Fin 14) :
    sharpLayerBound_aux_value M (List.ofFn J) = magnitude M J := by
  rw [magnitude, sharpLayerBound_aux_correct7]
  rfl

private def sharpLayerBound_aux_choices := List.sublistsLen 7 (List.finRange 14)

private def sharpLayerBound_aux_test (L : List (Fin 14)) : Bool :=
  decide (sharpLayerBound_aux_value witnessMatrix L ≤ 2) &&
    decide (sharpLayerBound_aux_value replacedMatrix L ≤ 1)

private theorem sharpLayerBound_aux_checked :
    sharpLayerBound_aux_choices.all sharpLayerBound_aux_test = true := by
  decide +kernel

theorem sharpLayerBound_aux_card : witnessBases.card = 3432 := by
  unfold witnessBases
  rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  · decide +kernel
  · intro A B h
    apply Subtype.ext
    simpa using congrArg (fun f : Fin 7 → Fin 14 ↦ Finset.univ.image f) h

private theorem sharpLayerBound_aux_lists :
    witnessBases.image List.ofFn = sharpLayerBound_aux_choices.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro L hL
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hJ
    rw [List.mem_toFinset, sharpLayerBound_aux_choices, List.mem_sublistsLen]
    refine ⟨?_, List.length_ofFn⟩
    rw [List.ofFn_eq_map, Finset.listMap_orderEmbOfFin_finRange]
    exact List.sublist_of_subperm_of_sortedLE
      ((A.val.sort_nodup _).subperm fun i _ ↦ List.mem_finRange i)
      A.val.sortedLT_sort.sortedLE (List.sortedLT_finRange 14).sortedLE
  · rw [Finset.card_image_of_injective _ List.ofFn_injective, sharpLayerBound_aux_card]
    apply (List.toFinset_card_le _).trans
    rw [sharpLayerBound_aux_choices, List.length_sublistsLen, List.length_finRange]
    decide +kernel

theorem sharpDistanceWitness_aux_count :
    (witnessBases.filter fun J ↦ magnitude replacedMatrix J ≠ 0).card = 448 := by
  let P := fun L ↦ sharpLayerBound_aux_value replacedMatrix L ≠ 0
  have eq : (witnessBases.filter fun J ↦ magnitude replacedMatrix J ≠ 0).image List.ofFn =
      sharpLayerBound_aux_choices.toFinset.filter P := by
    rw [← sharpLayerBound_aux_lists]
    ext L
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨J,⟨hJ,h⟩,rfl⟩
      exact ⟨⟨J,hJ,rfl⟩, by simpa only [P, sharpLayerBound_aux_value_eq] using h⟩
    · rintro ⟨⟨J,hJ,rfl⟩,h⟩
      exact ⟨J,⟨hJ,by simpa only [P, sharpLayerBound_aux_value_eq] using h⟩,rfl⟩
  have nd : sharpLayerBound_aux_choices.Nodup :=
    List.nodup_sublistsLen 7 (List.sortedLT_finRange 14).nodup
  rw [← Finset.card_image_of_injective _ List.ofFn_injective, eq, nd.card_eq_countP]
  unfold P
  decide +kernel

theorem sharpLayerBound_aux_tested (J : Fin 7 → Fin 14) (hJ : J ∈ witnessBases) :
    magnitude witnessMatrix J ≤ 2 ∧ magnitude replacedMatrix J ≤ 1 := by
  have h : List.ofFn J ∈ sharpLayerBound_aux_choices := by
    rw [← List.mem_toFinset, ← sharpLayerBound_aux_lists]
    exact Finset.mem_image_of_mem _ hJ
  simpa only [sharpLayerBound_aux_test, Bool.and_eq_true, decide_eq_true_eq,
    sharpLayerBound_aux_value_eq] using List.all_eq_true.mp sharpLayerBound_aux_checked _ h

theorem sharpLayerBound_aux_bound (M : sharpLayerBound_aux_Matrix) (d : ℕ)
    (h : ∀ J ∈ witnessBases, magnitude M J ≤ d) (J : Fin 7 → Fin 14) :
    magnitude M J ≤ d := by
  by_cases hj : Injective J
  · let S := Finset.univ.image J
    have hc : S.card = 7 := by rw [Finset.card_image_of_injective _ hj]; simp
    let K := S.orderEmbOfFin hc
    have hk : (fun i ↦ K i) ∈ witnessBases :=
      Finset.mem_image.mpr ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    have mem (i : Fin 7) : ∃ j, J j = K i := by
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hc i)
      exact ⟨j,e⟩
    choose σ he using mem
    have inj : Injective σ := fun i j e ↦
      K.injective (by rw [← he, ← he, e])
    let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj)
    have det := abs_det_submatrix_equiv_equiv (Equiv.refl _) e (M.submatrix id J)
    change |(M.submatrix id (J ∘ σ)).det| = |(M.submatrix id J).det| at det
    rw [show J ∘ σ = K from funext he] at det
    have hb := h _ hk
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.ofNat_inj] at det
    exact (show magnitude M J = magnitude M K from det.symm).trans_le hb
  · obtain ⟨i,j,hij,ne⟩ := Function.not_injective_iff.mp hj
    rw [magnitude, det_zero_of_column_eq ne (by simp [hij])]
    exact Nat.zero_le _

private theorem sharpLayerBound_aux_unimod :
    magnitude witnessMatrix ![0,1,2,7,8,9,11] = 1 := by
  rw [← sharpLayerBound_aux_value_eq]
  decide +kernel

theorem sharpDistanceWitness_aux_unimod :
    magnitude replacedMatrix ![0,1,2,3,8,9,11] = 1 := by
  rw [← sharpLayerBound_aux_value_eq]
  decide +kernel

theorem sharpLayerBound_aux_pres : Cap.Presents witnessMatrix (row witnessMatrix) := by
  refine ⟨?_, rfl⟩
  apply (GroupConstrainedIP.MinorBounds.independent_iff_square
    (witnessMatrix.map (Int.castRingHom ℚ))ᵀ).mpr
  refine ⟨![0,1,2,7,8,9,11], ?_⟩
  rw [← transpose_submatrix, det_transpose]
  have h := sharpLayerBound_aux_unimod
  have h' : ((witnessMatrix.submatrix id ![0,1,2,7,8,9,11]).det : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (h.trans_ne one_ne_zero))
  rw [Int.cast_det] at h'
  exact h'

theorem sharpLayerBound_aux_odd : ¬ 2 ∣ Cap.content witnessMatrix := by
  have h : Cap.content witnessMatrix ∣ magnitude witnessMatrix ![0,1,2,7,8,9,11] :=
    Cap.content_dvd _ _
  rw [sharpLayerBound_aux_unimod] at h
  rw [Nat.eq_one_of_dvd_one h]
  decide

theorem sharpLayerBound_aux_bin : bin (row witnessMatrix) = row₂ witnessMatrix :=
  (Saturation.rowSpace_eq_modTwo_of_odd_content sharpLayerBound_aux_pres
    sharpLayerBound_aux_odd).symm

abbrev sharpLayerBound_aux_rows := witnessMatrix.map (Int.castRingHom (ZMod 2))

private def sharpLayerBound_aux_left := {i : Fin 14 | i.val < 7}

private theorem sharpLayerBound_aux_first :
    ¬ Binary.Regular (Binary.project (row₂ witnessMatrix) sharpLayerBound_aux_left) := by
  apply Clique.fano _ ⟨1,by norm_num [sharpLayerBound_aux_left]⟩ ⟨2,by norm_num [sharpLayerBound_aux_left]⟩ ⟨3,by norm_num [sharpLayerBound_aux_left]⟩
    ⟨4,by norm_num [sharpLayerBound_aux_left]⟩ ⟨6,by norm_num [sharpLayerBound_aux_left]⟩ ⟨5,by norm_num [sharpLayerBound_aux_left]⟩ ⟨0,by norm_num [sharpLayerBound_aux_left]⟩
  · intro u v w
    let z := ![u,v,w,0,0,0,0]
    refine ⟨_,Binary.mem_project.mpr ⟨sharpLayerBound_aux_rows.vecMulLinear z,
      by rw [row₂, ← range_vecMulLinear]; exact ⟨z,rfl⟩,rfl⟩,?_⟩
    simp [z, vecMul, dotProduct, Fin.sum_univ_succ, sharpLayerBound_aux_rows, witnessMatrix]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Binary.mem_project.mp hx
    change y 4 = y 1 + y 2 ∧ y 6 = y 2 + y 3 ∧ y 5 = y 1 + y 3 ∧ y 0 = y 1 + y 2 + y 3
    have rows : ∀ i, let r := sharpLayerBound_aux_rows.row i
        r 4 = r 1 + r 2 ∧ r 6 = r 2 + r 3 ∧ r 5 = r 1 + r 3 ∧ r 0 = r 1 + r 2 + r 3 := by
      decide +kernel
    clear hx
    unfold row₂ at hy
    induction hy using Submodule.span_induction with
    | mem r hr => obtain ⟨i,rfl⟩ := hr; exact rows i
    | zero => simp
    | add x y _ _ ix iy =>
      obtain ⟨a,b,c,d⟩ := ix
      obtain ⟨e,f,g,h⟩ := iy
      simp only [Pi.add_apply,a,b,c,d,e,f,g,h]
      exact ⟨by abel, by abel, by abel, by abel⟩
    | smul c y _ iy =>
      obtain ⟨a,b,d,e⟩ := iy
      simp [a,b,d,e,mul_add]

private def sharpLayerBound_aux_extension (u v w : ZMod 2) : Fin 14 → ZMod 2 :=
  ![0,v+w,v+w,0,0,0,0,u+v+w,u,v,w,u+v,u+w,v+w]

private theorem sharpLayerBound_aux_second :
    ¬ Binary.Regular (Binary.project (Binary.dual (row₂ witnessMatrix))
      sharpLayerBound_aux_leftᶜ) := by
  apply Clique.fano _ ⟨8,by norm_num [sharpLayerBound_aux_left]⟩ ⟨9,by norm_num [sharpLayerBound_aux_left]⟩ ⟨10,by norm_num [sharpLayerBound_aux_left]⟩
    ⟨11,by norm_num [sharpLayerBound_aux_left]⟩ ⟨13,by norm_num [sharpLayerBound_aux_left]⟩ ⟨12,by norm_num [sharpLayerBound_aux_left]⟩ ⟨7,by norm_num [sharpLayerBound_aux_left]⟩
  · intro u v w
    have h : ∀ a b c i, sharpLayerBound_aux_rows.row i ⬝ᵥ sharpLayerBound_aux_extension a b c = 0 := by
      decide +kernel
    refine ⟨_,Binary.mem_project.mpr ⟨sharpLayerBound_aux_extension u v w,
      Binary.mem_dual.mpr ?_,rfl⟩,rfl,rfl,rfl⟩
    intro z hz
    unfold row₂ at hz
    induction hz using Submodule.span_induction with
    | mem r hr => obtain ⟨i,rfl⟩ := hr; exact h u v w i
    | zero => simp
    | add x y _ _ ix iy => rw [add_dotProduct,ix,iy,zero_add]
    | smul c y _ iy => rw [smul_dotProduct,iy,smul_zero]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Binary.mem_project.mp hx
    have zero (i : Fin 7) : sharpLayerBound_aux_rows.row i ⬝ᵥ y = 0 :=
      Binary.mem_dual.mp hy _ (Submodule.subset_span ⟨i,rfl⟩)
    have a := zero 4
    have b := zero 6
    have c := zero 5
    have d := zero 3
    change y 11 = y 8 + y 9 ∧ y 13 = y 9 + y 10 ∧ y 12 = y 8 + y 10 ∧
      y 7 = y 8 + y 9 + y 10
    simp [sharpLayerBound_aux_rows, witnessMatrix, dotProduct, Fin.sum_univ_succ,
      show (2 : ZMod 2) = 0 from rfl] at a b c d
    refine ⟨?_,?_,?_,?_⟩
    · rw [← CharTwo.neg_eq (y 11)]
      linear_combination -a
    · rw [← CharTwo.neg_eq (y 13)]
      linear_combination -b
    · rw [← CharTwo.neg_eq (y 12)]
      linear_combination -c
    · rw [← CharTwo.neg_eq (y 7)]
      linear_combination -d

end Minors

theorem sharpLayerBound_aux_layers : 2 ≤ layers (bin (row witnessMatrix)) := by
  rw [sharpLayerBound_aux_bin, layers_eq]
  have h₁ := (Flag.vanishing _).not.mpr sharpLayerBound_aux_first
  have h₂ : ¬ Binary.Regular (Binary.sectionSpace (row₂ witnessMatrix)
      sharpLayerBound_aux_leftᶜ) := by
    intro h
    apply sharpLayerBound_aux_second
    rw [← Binary.dual_sectionSpace]
    exact Binary.Regular.dual h
  have p := (Flag.vanishing _).not.mpr h₂
  exact le_trans (Nat.add_le_add (Nat.one_le_iff_ne_zero.mpr h₁)
    (Nat.one_le_iff_ne_zero.mpr p)) (Flag.concat _ sharpLayerBound_aux_left)

theorem sharpLayerBound_aux_plus {X : Type} [Fintype X]
    (U : BinarySpace E) (V : BinarySpace X) :
    layers U + layers V ≤ layers (directSum U V) := by
  let S : Set (E ⊕ X) := Set.range Sum.inl
  let l : E → S := fun i ↦ ⟨.inl i,i,rfl⟩
  let r : X → ↥(Sᶜ) := fun i ↦ ⟨.inr i,by simp [S]⟩
  let W := Binary.directSum U V
  have left : Replication.copies (Binary.project W S) l = U := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact hx.1
    · intro hz
      exact ⟨_,⟨Sum.elim z 0,Binary.mem_directSum.mpr ⟨hz,V.zero_mem⟩,rfl⟩,rfl⟩
  have right : Replication.copies (Binary.sectionSpace W Sᶜ) r = V := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact hx.1.2
    · intro hz
      refine ⟨_,Binary.mem_sectionSpace.mpr ⟨Sum.elim 0 z,
        Binary.mem_directSum.mpr ⟨U.zero_mem,hz⟩,?_,rfl⟩,rfl⟩
      funext i
      obtain ⟨j,hj⟩ := not_not.mp i.property
      change Sum.elim (0 : E → ZMod 2) z i.val = 0
      rw [← hj]
      rfl
  have li : Injective l := fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)
  have ri : Injective r := fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)
  have a := Device.Reading.injective (Binary.project W S) li
  have b := Device.Reading.injective (Binary.sectionSpace W Sᶜ) ri
  rw [left] at a
  rw [right] at b
  exact (Nat.add_le_add a b).trans (Flag.concat W S)

end GroupOptimization.DeltaModularIP
end
