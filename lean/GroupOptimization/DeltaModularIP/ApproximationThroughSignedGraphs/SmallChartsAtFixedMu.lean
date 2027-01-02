import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.Definitions
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ProjectionsSectionsAndReduction

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section SmallChartProof

open Shared Shared.OddPivot GroupSFM GroupConstrainedIP
  GroupConstrainedIP.Certificates TrimodularIP.Program

private def smallChartsAtFixedMu_aux_frac {n : ℕ} (x : Fin n → ℚ) : IP.Fractions n :=
  ⟨fun i ↦ (x i).num, fun i ↦ (x i).den, fun i ↦ (x i).den_pos⟩

private theorem smallChartsAtFixedMu_aux_output {n r D : ℕ}
    (B : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n)
    (full : LinearIndependent ℚ (overQ B).row) (cap : μ (row B) ≤ D) (cert : Certified B I) :
    let C := chart B I
    SmallCharts D (row B) r (.pair (.vec r fun i ↦
      .fractions (smallChartsAtFixedMu_aux_frac (C i))) (matrix C)) := by
  let C := chart B I
  have pres : Cap.Presents B (row B) := ⟨full, rfl⟩
  have mem (i) : C.row i ∈ row B := by
    change C.row i ∈ Cap.rowSpace B
    rw [Cap.rowSpace_eq_range]
    exact ⟨((overQ B).submatrix id I)⁻¹ i, by rw [mulVecLin_apply, mulVec_transpose]; rfl⟩
  have unit (i j) : C i (I j) = if i = j then 1 else 0 := by
    change C.submatrix id I i j = _
    rw [show C.submatrix id I = 1 from cert.identity, Matrix.one_apply]
  have hi : Function.Injective I := by
    intro i j hij
    by_contra h
    have := unit i i
    rw [hij, unit, ite_eq_right h, ite_eq_left rfl] at this
    exact zero_ne_one this
  let J : Fin r ↪ Fin n := ⟨I, hi⟩
  have onto := OddChart.read_onto_of_rows (row B) I (fun i ↦ ⟨_, mem i, unit i⟩)
  have inj := OddChart.read_injOn (row B) pres.dim I onto
  have basis : BasisSet (row B) (Set.range J) := by
    constructor
    · intro x y h
      exact Subtype.ext (inj x.property y.property (funext fun j ↦ congrFun h ⟨I j, j, rfl⟩))
    · intro f
      have hv : (fun j ↦ f ⟨I j, j, rfl⟩) ∈ (row B).map (Replication.read ℚ I) :=
        by rw [onto]; exact Submodule.mem_top
      obtain ⟨x, hx, e⟩ := hv
      refine ⟨⟨x, hx⟩, funext ?_⟩
      rintro ⟨_, j, rfl⟩
      exact congrFun e j
  obtain ⟨Φ, hΦ, ratioΦ, _⟩ :=
    chartsAndSmallBases.1 (row B) Bᵀ J ⟨full, rfl⟩ basis
  have eq : Φ = Cᵀ := by
    have e (i) : Φ.col i = C.row i := by
      apply inj _ (mem i)
      · funext j
        change Φ.submatrix J id j i = C i (I j)
        rw [hΦ.2, Matrix.one_apply, unit]
        simp only [@eq_comm _ j i]
      · rw [← hΦ.1.2]
        exact Submodule.subset_span ⟨i, rfl⟩
    exact Matrix.ext fun j i ↦ congrFun (e i) j
  subst Φ
  have odd (i j) : Odd (C i j).den := by
    rw [Nat.odd_iff]
    have h : ¬ 2 ∣ (C i j).den := cert.oddDen i j
    omega
  have binary := ((projectionsSectionsAndReduction.1 (row B) ∅).2.2.2 2).2.2.1 J Cᵀ hΦ
    (fun j i ↦ (odd i j).coprime_two_right)
  refine ⟨I, C, hΦ, ?_, odd, binary.1, binary.2, rfl⟩
  · intro i j
    let q := C i j
    let a := π Bᵀ (Function.update I i j)
    let b := π Bᵀ I
    have bound (K : Fin r → Fin n) : (π Bᵀ K).natAbs ≤ D := by
      rw [natAbs_π, transpose_transpose]
      exact pres.atMost_iff.mp (μ_le_iff.mp cap) K
    have nz : b.natAbs ≠ 0 := by
      unfold b
      rw [natAbs_π, transpose_transpose]
      exact (OddPivot.ratio B I cert.validPivot).1
    have eqn : q = (a : ℚ) / b := ratioΦ i j
    have den : q.den ≤ b.natAbs := by
      apply Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
      rw [eqn, Rat.intCast_div_eq_divInt]
      simpa using Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a b)
    have num : q.num.natAbs ≤ D := by
      have e := (OddPivot.ratio B I cert.validPivot).2 i j
      have ea : a.natAbs = Cap.normalized B (Function.update I i j) := natAbs_π _ _
      have eb : b.natAbs = Cap.normalized B I := natAbs_π _ _
      apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero nz)
      calc
        b.natAbs * q.num.natAbs = a.natAbs * q.den := by rw [ea, eb]; exact e
        _ ≤ D * b.natAbs := Nat.mul_le_mul (bound _) den
        _ = _ := mul_comm _ _
    exact ⟨num, q.den_pos, den.trans (bound I)⟩

private theorem smallChartsAtFixedMu_aux_format {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {C : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℚ} (D : ℕ)
    (data : SP E (fun i ↦ matrix (C i))) (h : ∀ i j k, C i j k ∈ values D) :
    SP E (fun i ↦ .vec (r i) fun j ↦ .fractions (smallChartsAtFixedMu_aux_frac (C i j))) := by
  refine data.len.vec fun _ l j ↦ ?_
  have rowData := (data.pull l).get (i := fun i ↦ i.2) j
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine rowData.len.vector fun _ k s ↦ ?_
    exact lookUp (values D) ((rowData.pull k).entry s)
      (fun i ↦ h i.1.1 i.1.2 i.2) (fun q ↦ (q.num : ℚ))
  · refine rowData.len.vector fun _ k s ↦ ?_
    exact lookUp (values D) ((rowData.pull k).entry s)
      (fun i ↦ h i.1.1 i.1.2 i.2) (fun q ↦ (q.den : ℚ))

private structure smallChartsAtFixedMu_aux_task (D : ℕ) where
  r : ℕ
  n : ℕ
  B : Matrix (Fin r) (Fin n) ℤ
  full : LinearIndependent ℚ (overQ B).row
  cap : μ (row B) ≤ D

/-- Lemma 10.10 (Small charts at fixed μ). For fixed D ≥ 1 and an integral row basis
with μ ≤ D, compute in strongly polynomial time a chart whose binary reduction is a basis
of the binary space. Each entry is given as a/b with |a| ≤ D and odd 1 ≤ b ≤ D. -/
theorem smallChartsAtFixedMu (D : ℕ) (hD : 1 ≤ D) :
    ∃ (q : Program) (d e : ℕ), ∀ {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ),
      LinearIndependent ℚ (overQ B).row → μ (row B) ≤ D →
      StrongRun q d e (r + n) (.pair (.idx n) (.integerMatrix B)) (SmallCharts D (row B) r) := by
  let Ω := smallChartsAtFixedMu_aux_task D
  let N := fun i : Ω ↦ i.r + i.n
  let src := fun i : Ω ↦ start (input i.B)
  let accept := fun i : Ω ↦ SmallCharts D (row i.B) i.r
  have words : Time N (fun i ↦ (src i).words) := by
    have r : Time N (fun i ↦ i.r) := Small.base.mono fun _ ↦ Nat.le_add_right ..
    have n : Time N (fun i ↦ i.n) := Small.base.mono fun _ ↦ Nat.le_add_left ..
    have mat := ((r.mul ((n.add n).add (.const 1))).add r).add (.const 1)
    simp only [src, start, input, Value.integerMatrix, Value.words, Value.integerVector,
      Value.rats_words, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ((Small.const _).add (((n.add (.const 1)).add mat).add (.const 1))).add (.const 1)
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  have proc : Computes E accept := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun F data ↦ ?_
    obtain ⟨I, out, cert⟩ := OddPivot.compute D data (fun i ↦ i.full) (fun i ↦ i.cap)
    have q := out.snd.fst
    have code := smallChartsAtFixedMu_aux_format D q
      (fun i ↦ values_ok i.B (I i) (cert i).validPivot i.cap)
    exact ⟨_, code.both q, fun i ↦ smallChartsAtFixedMu_aux_output _ _ i.full i.cap (cert i)⟩
  obtain ⟨_, data, ok⟩ := proc
  obtain ⟨q, d, e, run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := accept) data ok
  exact ⟨.code q, d, e, fun {_ _} B full cap ↦
    strongRun_code.mpr (run ⟨_, _, B, full, cap⟩)⟩

end SmallChartProof
end GroupOptimization.DeltaModularIP
end
