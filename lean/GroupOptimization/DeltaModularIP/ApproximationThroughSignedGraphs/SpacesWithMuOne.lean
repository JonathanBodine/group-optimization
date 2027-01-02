import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SpacesWithMuOneHelpers
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.LatticeBasesAndDuality

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section CapOne

open Shared

variable {E : Type} [Fintype E] {r : ℕ} {L : RationalSpace E}

omit [Fintype E] in
private theorem spacesWithMuOne_aux_identity {I : Fin r → E} {C : Matrix (Fin r) E ℚ}
    (hc : Chart L I Cᵀ) : C.submatrix id I = 1 := by
  have h := congrArg Matrix.transpose hc.2
  simpa only [transpose_submatrix, transpose_transpose, transpose_one] using h

private theorem spacesWithMuOne_aux_all (h : μ L = 1) {I : Fin r → E}
    {C : Matrix (Fin r) E ℚ} (hc : Chart L I Cᵀ) : C.IsTotallyUnimodular := by
  have idC := spacesWithMuOne_aux_identity hc
  have eq : Display.space C = L := hc.1.2
  have bound : Cap.AtMost (Display.space C) 1 := eq.symm ▸ μ_le_iff.mp h.le
  have one : 1 ∈ Schur.magnitudes C := ⟨one_ne_zero, I, by rw [idC, det_one, abs_one]⟩
  apply Saturation.isTotallyUnimodular_of_identity idC
  intro J
  by_cases hn : (C.submatrix id J).det = 0
  · exact ⟨0, hn.symm⟩
  rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp
      (Display.unitFull_of_cap_one one bound J hn) with hp | hm
  · exact ⟨1, hp.symm⟩
  · exact ⟨-1, by simpa using hm.symm⟩

private theorem spacesWithMuOne_aux_chart (L : RationalSpace E) :
    ∃ (r : ℕ) (I : Fin r → E) (C : Matrix (Fin r) E ℚ), Chart L I Cᵀ := by
  obtain ⟨B, hb⟩ := Cap.exists_presentation L
  obtain ⟨I, hI⟩ := hb.exists_ne_zero
  let M := (overQ B).submatrix id I
  have ne : M.det ≠ 0 := by
    have h := Int.cast_ne_zero (α := ℚ) |>.mpr (Int.natAbs_ne_zero.mp hI)
    rw [Int.cast_det] at h
    exact h
  let C := M⁻¹ * overQ B
  have hi : C.submatrix id I = 1 := nonsing_inv_mul M (isUnit_iff_ne_zero.mpr ne)
  have hs := Gain.chart_span (overQ B) M ne one_ne_zero
  rw [one_smul] at hs
  refine ⟨_, I, C, ⟨?_, hs.trans hb.2⟩, ?_⟩
  · apply (GroupConstrainedIP.MinorBounds.independent_iff_square Cᵀ).mpr
    exact ⟨I, by rw [← transpose_submatrix, det_transpose, hi, det_one]; exact one_ne_zero⟩
  · rw [← transpose_submatrix, hi, transpose_one]

private theorem spacesWithMuOne_aux_rows (h : μ L = 1) {I : Fin r → E}
    {C : Matrix (Fin r) E ℚ} (hc : Chart L I Cᵀ) : ChartRows L C := by
  obtain ⟨T, ht, rfl⟩ := Saturation.integral_of_rational_tu (spacesWithMuOne_aux_all h hc)
  have eq : Cap.rowSpace T = L := hc.1.2
  have idT := spacesWithMuOne_aux_identity hc
  refine ⟨T, rfl, le_antisymm ?_ ?_, by rw [← eq]; exact (Binary.tu_lift ht).2.symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← eq]
    exact Submodule.subset_span ⟨i, rfl⟩
  · intro x hx
    change (fun e ↦ (x e : ℚ)) ∈ L at hx
    rw [← eq, Cap.rowSpace_eq_range] at hx
    obtain ⟨c, he⟩ := hx
    rw [mulVecLin_apply, mulVec_transpose] at he
    have coeff (j) : c j = (x (I j) : ℚ) := by
      have unit (i) : (T i (I j) : ℚ) = if i = j then 1 else 0 := by
        simpa [Matrix.one_apply] using congrArg (fun A ↦ A i j) idT
      simpa [vecMul, dotProduct, unit] using congrFun he (I j)
    have repr : x = ∑ i, x (I i) • T.row i := by
      funext j
      apply Int.cast_injective (α := ℚ)
      simpa [vecMul, dotProduct, coeff, Finset.sum_apply] using (congrFun he j).symm
    rw [repr]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

section ExactCode

open GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates
  TrimodularIP.Program DisplayTree RecoverRegular

open private ternary ternaryCode equalCode unitPivot unitPivotCode pivot_iff from GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayUnit
open private independent sameRows from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin
open private inclusionCode from GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

private structure spacesWithMuOne_aux_task where
  n : ℕ
  r : ℕ
  s : ℕ
  B : Matrix (Fin r) (Fin n) ℤ
  T : Matrix (Fin s) (Fin n) ℤ
  full : LinearIndependent ℚ (overQ B).row
  tu : TU T

private def spacesWithMuOne_aux_size (i : spacesWithMuOne_aux_task) := i.n + i.r + i.s

private def spacesWithMuOne_aux_input (i : spacesWithMuOne_aux_task) :=
  start (comparisonInput i.Bᵀ i.T)

private def spacesWithMuOne_aux_pivot (i : spacesWithMuOne_aux_task) :=
  unitPivot i.B

private def spacesWithMuOne_aux_trial (i : spacesWithMuOne_aux_task) :=
  (spacesWithMuOne_aux_pivot i).map ternary

private def spacesWithMuOne_aux_ok (i : spacesWithMuOne_aux_task) :=
  overQ (spacesWithMuOne_aux_trial i) = spacesWithMuOne_aux_pivot i ∧
  row₂ (spacesWithMuOne_aux_trial i) = row₂ i.T

private theorem spacesWithMuOne_aux_transpose {F : Env spacesWithMuOne_aux_task}
    (data : SP F (fun i ↦ comparisonInput i.Bᵀ i.T)) :
    SP F (fun i ↦ .integerMatrix i.B) := by
  have tr : SP F (fun i ↦ .mat (overQ i.B)ᵀ) := data.fst
  have dim : SP F (fun i ↦ .idx i.r) :=
    tr.matrixRank.congr fun i ↦ congrArg Value.idx (Normal.rank i.full)
  exact tr.transposed dim

private theorem spacesWithMuOne_aux_compare {Ω : Type} {F : Env Ω} {r s n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {B : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    (dim : SP F (fun i ↦ .idx (n i)))
    (left : SP F (fun i ↦ BinaryCode.matrix ((A i).map (Int.castRingHom (ZMod 2)))))
    (right : SP F (fun i ↦ BinaryCode.matrix ((B i).map (Int.castRingHom (ZMod 2))))) :
    SP F (fun i ↦ .bit (decide (row₂ (A i) = row₂ (B i)))) := by
  have a := BinaryCode.tableCode dim left
  have b := BinaryCode.tableCode dim right
  have both := (inclusionCode b a).conj (inclusionCode a b)
  refine both.iff fun i ↦ ?_
  rw [(BinaryCode.sweep _).2, (BinaryCode.sweep _).2, ← le_antisymm_iff]
  rfl

private theorem spacesWithMuOne_aux_prepare {F : Env spacesWithMuOne_aux_task}
    (data : SP F (fun i ↦ comparisonInput i.Bᵀ i.T)) :
    SP F (fun i ↦ .pair (.integerMatrix (spacesWithMuOne_aux_trial i))
      (.bit (decide (spacesWithMuOne_aux_ok i)))) := by
  have args : SP F (fun i ↦ OddPivot.input i.B) :=
    data.fst.len.both (spacesWithMuOne_aux_transpose data)
  have piv : SP F (fun i ↦ .mat (spacesWithMuOne_aux_pivot i)) := unitPivotCode args
  have trial : SP F (fun i ↦ .integerMatrix (spacesWithMuOne_aux_trial i)) := ternaryCode piv
  have same := equalCode (M := fun i ↦ overQ (spacesWithMuOne_aux_trial i)) trial piv
  have left := spacesWithMuOne_aux_bits trial (by
    intro i j k
    simp only [spacesWithMuOne_aux_trial, Matrix.map_apply, ternary]
    split_ifs
    · exact ⟨1,rfl⟩
    · exact ⟨-1,by decide⟩
    · exact ⟨0,rfl⟩)
  have right := spacesWithMuOne_aux_bits data.snd (fun i ↦ i.tu.apply)
  have both := spacesWithMuOne_aux_compare data.fst.len left right
  exact trial.both ((same.conj both).iff (B := spacesWithMuOne_aux_ok) fun _ ↦ Iff.rfl)

private theorem spacesWithMuOne_aux_correct (i : spacesWithMuOne_aux_task) :
    spacesWithMuOne_aux_ok i ∧ TU (spacesWithMuOne_aux_trial i) ↔
      Exact (row i.B) (row₂ i.T) := by
  rw [spacesWithMuOne_aux_exact]
  have eq : μ (row i.B) = 1 ↔ overQ (spacesWithMuOne_aux_trial i) =
      spacesWithMuOne_aux_pivot i ∧ TU (spacesWithMuOne_aux_trial i) := pivot_iff i.B
  rw [eq]
  have reduce (he : overQ (spacesWithMuOne_aux_trial i) = spacesWithMuOne_aux_pivot i)
      (ht : TU (spacesWithMuOne_aux_trial i)) :
      bin (row i.B) = row₂ (spacesWithMuOne_aux_trial i) := by
    have span := Gain.chart_span (overQ (independent i.B))
      ((overQ (independent i.B)).submatrix id (Normal.cols (sameRows i.B).1))
      (Normal.unit (sameRows i.B).1).ne_zero one_ne_zero
    rw [one_smul] at span
    have same : row (spacesWithMuOne_aux_trial i) = row i.B := by
      unfold row
      rw [he]
      exact span.trans (sameRows i.B).2
    rw [← same]
    exact (Shared.Binary.tu_lift ht).2
  exact ⟨fun ⟨⟨he, hs⟩, ht⟩ ↦ ⟨⟨he, ht⟩, (reduce he ht).trans hs⟩,
    fun ⟨⟨he, ht⟩, hs⟩ ↦ ⟨⟨he, (reduce he ht).symm.trans hs⟩, ht⟩⟩

private theorem spacesWithMuOne_aux_test : ExactnessTest := by
  let N := spacesWithMuOne_aux_size
  let src := spacesWithMuOne_aux_input
  have words : Time N (fun i ↦ (src i).words) := by
    have n : Time N (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold N spacesWithMuOne_aux_size; omega
    have r : Time N (fun i ↦ i.r) := Small.base.mono fun i ↦ by unfold N spacesWithMuOne_aux_size; omega
    have s : Time N (fun i ↦ i.s) := Small.base.mono fun i ↦ Nat.le_add_left ..
    have m := ((n.mul ((r.add r).add (.const 1))).add n).add (.const 1)
    have t := ((s.mul ((n.add n).add (.const 1))).add s).add (.const 1)
    simp only [src, spacesWithMuOne_aux_input, start, comparisonInput, Value.integerMatrix,
      Value.words, Value.integerVector, Value.rats_words, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    exact ((Small.const _).add ((m.add t).add (.const 1))).add (.const 1)
  let F := make N src words
  have arg : Act F src := Act.arg _ rfl
  have ready : Act F (fun i ↦ .pair (.integerMatrix (spacesWithMuOne_aux_trial i))
      (.bit (decide (spacesWithMuOne_aux_ok i)))) :=
    mapAct arg.fst arg.snd fun _ data ↦ spacesWithMuOne_aux_prepare data
  have dim : Act F (fun i ↦ .idx i.n) := arg.snd.fst.len
  obtain ⟨_, _, _, test⟩ := testingTotalUnimodularity
  obtain ⟨out, code, ok⟩ := subroutine (dim.pair ready.fst)
    ((indexBound ready.fst.len).add (indexBound dim)) fun i ↦ test (spacesWithMuOne_aux_trial i)
  have result : Act F (fun i ↦ .bit (decide (TU (spacesWithMuOne_aux_trial i)))) := by
    apply actCongr code
    intro i
    obtain ⟨b, hb, ht⟩ := ok i
    rw [hb]
    exact congrArg Value.bit (Bool.eq_iff_iff.mpr (ht.trans decide_eq_true_iff.symm))
  have ans : Act F (fun i ↦ .bit (decide (Exact (row i.B) (row₂ i.T)))) :=
    mapAct arg.fst (ready.snd.pair result) fun _ x ↦
      (x.fst.conj x.snd).iff spacesWithMuOne_aux_correct
  obtain ⟨q, d, e, run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i o ↦ o = .bit (decide (Exact (row i.B) (row₂ i.T)))) ans (fun _ ↦ rfl)
  refine ⟨.code q, d, e, ?_⟩
  intro n r s L B T hB ht
  have eq : row B = L := hB.2
  subst L
  exact strongRun_code.mpr (run ⟨n, r, s, B, T, hB.1, ht⟩)

end ExactCode

/-- Lemma 10.3 (Spaces with μ = 1). Some chart is TU iff every chart is TU iff
μ = 1. Then any chart generates the lattice and reduces to the binary space.
Projections and sections preserve μ = 1 and commute with binary reduction.
Exactness can be decided in strongly polynomial time. -/
theorem spacesWithMuOne :
    (∀ {E : Type} [Fintype E] (L : RationalSpace E),
      (μ L = 1 ↔ ∃ (r : ℕ) (I : Fin r → E) (C : Matrix (Fin r) E ℚ),
        Chart L I Cᵀ ∧ C.IsTotallyUnimodular) ∧
      (μ L = 1 ↔ ∀ {r : ℕ} (I : Fin r → E) (C : Matrix (Fin r) E ℚ),
        Chart L I Cᵀ → C.IsTotallyUnimodular) ∧
      (μ L = 1 → ∀ {r : ℕ} (I : Fin r → E) (C : Matrix (Fin r) E ℚ),
        Chart L I Cᵀ → ChartRows L C) ∧
      (μ L = 1 → ∀ X : Set E, μ (proj L X) = 1 ∧ μ (sect L X) = 1 ∧
        bin (proj L X) = proj (bin L) X ∧ bin (sect L X) = sect (bin L) X)) ∧
    ExactnessTest := by
  constructor
  · intro E _ L
    have converse {r : ℕ} {I : Fin r → E} {C : Matrix (Fin r) E ℚ}
        (hc : Chart L I Cᵀ) (htu : C.IsTotallyUnimodular) : μ L = 1 := by
      obtain ⟨T, ht, rfl⟩ := Saturation.integral_of_rational_tu htu
      have eq : Cap.rowSpace T = L := hc.1.2
      rw [← eq]
      exact le_antisymm (μ_le_iff.mpr (Binary.tu_lift ht).1) (Cap.rho_pos _)
    obtain ⟨r, I, C, hc⟩ := spacesWithMuOne_aux_chart L
    refine ⟨⟨fun h ↦ ⟨r, I, C, hc, spacesWithMuOne_aux_all h hc⟩, ?_⟩,
      ⟨fun h _ _ _ ↦ spacesWithMuOne_aux_all h, fun h ↦ converse hc (h I C hc)⟩,
      fun h _ _ _ ↦ spacesWithMuOne_aux_rows h, ?_⟩
    · rintro ⟨_, _, _, h, ht⟩
      exact converse h ht
    intro h X
    have cap := μ_le_iff.mp h.le
    have flip {K : Type} [Field K] (U : Submodule K (E → K)) :
        dual (sect U X) = proj (dual U) X := Binary.dual_sectionSpace U X
    have dualCap := (latticeBasesAndDuality L).2.2.1.trans h
    have secCap : μ (sect L X) = 1 := by
      rw [← (latticeBasesAndDuality (sect L X)).2.2.1, flip]
      exact le_antisymm ((Cap.rho_project_le (dual L) X).trans dualCap.le) (Cap.rho_pos _)
    refine ⟨le_antisymm ((Cap.rho_project_le L X).trans h.le) (Cap.rho_pos _), secCap,
      (Saturation.project_modTwo_of_atMost_one cap X).symm, ?_⟩
    have dualEq : dual (bin (sect L X)) = dual (sect (bin L) X) := by
      rw [← (latticeBasesAndDuality (sect L X)).2.2.2.2, flip, flip,
        ← (latticeBasesAndDuality L).2.2.2.2]
      exact (Saturation.project_modTwo_of_atMost_one (μ_le_iff.mp dualCap.le) X).symm
    simpa only [dual_eq, Binary.dual_dual] using congrArg dual dualEq
  · exact spacesWithMuOne_aux_test

end CapOne
end GroupOptimization.DeltaModularIP
end
