import GeneralDeltaChallenges.DisplayUnit
import GeneralDeltaIP.RegularFromCap.Saturated
import GeneralDeltaIP.Saturation.Regular
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.ScaledChart.Shape
import GeneralDeltaIP.SignTest.Results
import GeneralDeltaIP.BitPrograms.Results

/-! # A pivot chart test for cap one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open Cap OddPivot RecoverRegular
open scoped Classical

open private independent sameRows from GeneralDeltaIP.RegularFromCap.Saturated

variable {r n : ℕ}

private def ternary (q : ℚ) : ℤ := if q = 1 then 1 else if q = -1 then -1 else 0

private theorem uniqueChart {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}
    (v : valid H I) {M : Matrix (Fin r) (Fin n) ℚ} (idM : M.submatrix id I = 1)
    (rows : ∀ i, M.row i ∈ Cap.rowSpace H) : M = chart H I := by
  simp only [Cap.rowSpace_eq_range,LinearMap.mem_range,mulVecLin_apply,
    mulVec_transpose] at rows
  choose c hc using rows
  let C := Matrix.of c
  have eq : C * overQ H = M := Matrix.ext fun i j ↦ congrFun (hc i) j
  have inv : C = ((overQ H).submatrix id I)⁻¹ := by
    have h : C * (overQ H).submatrix id I = 1 := by
      rw [← eq] at idM
      exact idM
    rw [← Matrix.one_mul ((overQ H).submatrix id I)⁻¹,← h,Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr v), Matrix.mul_one]
  exact eq.symm.trans (by rw [inv]; rfl)

private theorem criterion (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n)
    (v : valid H I) :
    rho (Cap.rowSpace H) = 1 ↔
    overQ ((chart H I).map ternary) = chart H I ∧
      ((chart H I).map ternary).IsTotallyUnimodular := by
  constructor
  · intro h
    have pres : Presents H (Cap.rowSpace H) := ⟨full_of_valid v,rfl⟩
    have nz := (normalized_ne_zero_iff H I).mp ((valid_iff H I).mp v)
    obtain ⟨M,tu,idM,rows⟩ := Saturation.exists_rational_tu_chart pres (rho_le_iff.mp h.le) nz
    rw [← uniqueChart v idM rows]
    obtain ⟨B,ok,rfl⟩ := Saturation.integral_of_rational_tu tu
    have eq : (B.map (Int.castRingHom ℚ)).map ternary = B := by
      ext i j
      obtain ⟨s,hs⟩ := ok.apply i j
      rw [map_apply,map_apply,← hs]
      cases s <;> decide
    rw [eq]
    exact ⟨rfl,ok⟩
  · rintro ⟨exactQ,tu⟩
    have same : Cap.rowSpace ((chart H I).map ternary) = Cap.rowSpace H := by
      change Submodule.span ℚ (Set.range (overQ _).row) = _
      rw [exactQ]
      have span := Gain.chart_span (overQ H) ((overQ H).submatrix id I) v one_ne_zero
      rw [one_smul] at span
      exact span
    rw [← same]
    exact le_antisymm (rho_le_iff.mpr (Binary.tu_lift tu).1) (rho_pos _)

private def pivot (H : Matrix (Fin r) (Fin n) ℤ) :=
  chart (independent H) (Normal.cols (sameRows H).1)

private theorem pivot_iff (H : Matrix (Fin r) (Fin n) ℤ) :
    rho (Cap.rowSpace H) = 1 ↔
      overQ ((pivot H).map ternary) = pivot H ∧ ((pivot H).map ternary).IsTotallyUnimodular := by
  rw [← (sameRows H).2]
  exact criterion _ _ (Normal.unit (sameRows H).1).ne_zero

section

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {M N : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ}

private theorem pivotCode (data : SP E (fun i ↦ input (H i))) :
    SP E (fun i ↦ .mat (pivot (H i))) := by
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have selected : SP E (fun i ↦ .mat (overQ (independent (H i)))) := mat.pickRows ids
  have tr := selected.transposed data.fst
  have order : SP E (fun i ↦ indices (Normal.cols (sameRows (H i)).1)) :=
    tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (sameRows (H i)).1)
  exact chartCode (H := fun i ↦ independent (H i)) order data.fst selected
    (fun i ↦ (Normal.unit (sameRows (H i)).1).ne_zero)

private theorem ternaryCode (h : SP E (fun i ↦ .mat (M i))) :
    SP E (fun i ↦ .integerMatrix ((M i).map ternary)) := by
  refine h.len.vec fun _ l j ↦ ?_
  have row := (h.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vector fun F p k ↦ ?_
  have q := (row.pull p).entry k
  have u := Run.oneQ F
  refine ((q.eqQ u).ite u ((q.eqQ u.negQ).ite u.negQ (Run.zeroQ F))).congr fun i ↦ ?_
  simp [ternary,apply_ite Value.rat]

private theorem sameBit {p q : Prop} (dp : Decidable p) (dq : Decidable q) (h : p ↔ q) :
    Value.bit (@decide p dp) = Value.bit (@decide q dq) := by
  cases propext h
  rw [Subsingleton.elim dp dq]

private theorem equalCode (m : SP E (fun i ↦ .mat (M i))) (n : SP E (fun i ↦ .mat (N i))) :
    SP E (fun i ↦ .bit (decide (M i = N i))) := by
  refine (m.len.all (R := fun i j ↦ M i j = N i j) ?_).iff fun i ↦
    ⟨fun e ↦ Matrix.ext fun j ↦ congrFun (e j),fun e ↦ by rw [e]; simp⟩
  intro _ l j
  have x := (m.pull l).get (i := fun i ↦ i.2) j
  have y := (n.pull l).get (i := fun i ↦ i.2) j
  have same := x.len.all (R := fun i k ↦ M i.1 i.2 k = N i.1 i.2 k)
    fun _ p k ↦ ((x.pull p).entry k).eqQ ((y.pull p).entry k)
  exact same.congr fun _ ↦ sameBit _ _ funext_iff.symm

end

open TrimodularIP.Margin

theorem unitCode : UnitCode := by
  intro Ω src n r H h
  have arg := bitData_iff.mp h
  have p : Binary src (fun i ↦ .mat (pivot (H i))) :=
    Binary.map arg.fst arg.snd fun _ d ↦ pivotCode (H := H) d
  have t : Binary src (fun i ↦ .integerMatrix ((pivot (H i)).map ternary)) :=
    Binary.map arg.fst p fun _ d ↦ ternaryCode d
  have tu := SignTable.testTU arg.snd.fst t
  apply bitData_iff.mpr
  refine Binary.map arg.fst ((t.pair p).pair tu) fun _ d ↦ ?_
  exact ((equalCode (M := fun i ↦ overQ ((pivot (H i)).map ternary)) d.fst.fst
    d.fst.snd).conj d.snd).iff fun i ↦ (pivot_iff (H i)).symm

end GroupOptimization.GeneralDeltaIP.DisplayTree
