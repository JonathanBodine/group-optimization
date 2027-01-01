import GeneralDeltaChallenges.AstraUnits
import GeneralDeltaIP.DisplayReport.Results
import GeneralDeltaIP.Saturation.RankLoss

/-! # The chart, lattice basis and minor assertions of Lemma 10.3 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open OddPivot Binary Cap Saturation

variable {r n m D : ℕ} {H : Mat ℤ r n} {I : Fin r → Fin n}


open private uniqueChart from GeneralDeltaIP.DisplayUnit.Results

theorem is_tu (p : rho (Cap.rowSpace H) = 1) (v : valid H I) :
    (chart H I).IsTotallyUnimodular := by
  have pres : Cap.Presents H (Cap.rowSpace H) := ⟨full_of_valid v,rfl⟩
  have nz := (normalized_ne_zero_iff H I).mp ((valid_iff H I).mp v)
  obtain ⟨M,tu,idM,rows⟩ := exists_rational_tu_chart pres (rho_le_iff.mp p.le) nz
  rwa [← uniqueChart v idM rows]

theorem spans_chart {T : Mat ℤ r n} (v : valid H I) (e : overQ T = chart H I) :
    Cap.rowSpace T = Cap.rowSpace H := by
  change Submodule.span ℚ (Set.range (overQ T).row) = _
  rw [e]
  have span := Gain.chart_span (overQ H) ((overQ H).submatrix id I) v one_ne_zero
  rw [one_smul] at span
  exact span

theorem integral_chart {T : Mat ℤ r n} (v : valid H I) (e : overQ T = chart H I)
    {z : Fin n → ℤ} (hz : z ∈ integralPoints (Cap.rowSpace H)) : z = (z ∘ I) ᵥ* T := by
  rw [← spans_chart v e,mem_integralPoints,Cap.rowSpace_eq_range,LinearMap.mem_range] at hz
  obtain ⟨c,hc⟩ := hz
  change (overQ T)ᵀ *ᵥ c = _ at hc
  rw [mulVec_transpose] at hc
  have h : (overQ T).submatrix id I = 1 := by
    rw [e]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr v)
  have d : c = fun i ↦ (z (I i) : ℚ) := by
    calc
      _ = c ᵥ* (overQ T).submatrix id I := by rw [h,vecMul_one]
      _ = _ := funext fun i ↦ congrFun hc (I i)
  rw [d] at hc
  ext i
  apply Int.cast_injective (α := ℚ)
  simpa [vecMul,dotProduct,overQ] using (congrFun hc i).symm

theorem oneCharts : OneCharts := by
  intro r n H full
  dsimp only
  have one (I) (v : valid H I) (tu : (chart H I).IsTotallyUnimodular) :
      rho (Cap.rowSpace H) = 1 := by
    obtain ⟨T,t,e⟩ := integral_of_rational_tu tu
    rw [← spans_chart v e]
    exact le_antisymm (rho_le_iff.mpr (tu_lift t).1) (rho_pos _)
  have v : valid H (Normal.cols full) := (Normal.unit full).ne_zero
  refine ⟨⟨fun u ↦ ⟨_,v,is_tu u v⟩,fun ⟨I,h,p⟩ ↦ one I h p⟩,
    ⟨fun u _ t ↦ is_tu u t,fun t ↦ one _ v (t _ v)⟩,?_⟩
  intro u I t
  obtain ⟨T,p,e⟩ := integral_of_rational_tu (is_tu u t)
  exact ⟨T,p,e,(tu_lift p).2.symm.trans (congrArg modTwo (spans_chart t e)),
    fun _ hz ↦ integral_chart t e hz⟩

theorem oneMinors : OneMinors := by
  intro E _ L X _ h
  have b : AtMost L 1 := rho_le_iff.mp h.le
  exact ⟨le_antisymm (rho_le_iff.mpr (b.project X)) (rho_pos _),
    le_antisymm (rho_le_iff.mpr (b.sectionSpace X)) (rho_pos _),
    (project_modTwo_of_atMost_one b X).symm,modTwo_sectionSpace_of_atMost_one b X⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx
