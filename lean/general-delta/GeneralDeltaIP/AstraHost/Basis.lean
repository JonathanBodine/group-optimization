import GeneralDeltaIP.AstraHost.Cross

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical
open Terminal Relations Function BinaryMatroids findingSeparation_aux_search

/-! # Binary coordinates in a unimodular basis -/

open private GroupOptimization.GeneralDeltaIP.PortMinor.basis_iff from GeneralDeltaIP.PortFundamental.Results

variable {m : ℕ}

structure Chart (B : Board m) where
  J : Fin B.d → Fin B.n
  unit : IsUnit (B.H.submatrix id J).det

namespace Chart

variable {B : Board m} (D : Chart B)

abbrev A := B.H.submatrix id D.J
abbrev b := B.c ∘ D.J
abbrev read := (red D.A⁻¹).mulVecLin

theorem pick {R : Set (Bits (Fin B.d))} (sub : R ⊆ B.S)
    (sp : lin R = ⊤) (li : LinearIndependent (ZMod 2) (Subtype.val : R → _)) :
    ∃ D : Chart B, Set.range D.b = R := by
  have c : Fintype.card R = B.d := by
    have h := finrank_span_eq_card li
    rw [Subtype.range_coe,show Submodule.span (ZMod 2) R = ⊤ from sp] at h
    simpa using h.symm
  let e := (Fintype.equivFinOfCardEq c).symm
  choose J eq using fun i : Fin B.d ↦ show ∃ l, B.c l = (e i).val from sub (e i).property
  have he : B.c ∘ J = Subtype.val ∘ e := funext eq
  have ind : LinearIndependent (ZMod 2) (B.c ∘ J) := he.symm ▸ li.comp _ e.injective
  have inj := ind.injective.of_comp
  have rat := ((reduction _ B.tu).2.1 (Set.range J)).mpr
    ((linearIndepOn_range_iff inj B.c).mpr ind)
  have u := (GroupOptimization.GeneralDeltaIP.PortMinor.basis_iff (overQ B.H) J).mpr
    ((linearIndepOn_range_iff inj _).mp rat)
  refine ⟨⟨J,unit_minor B.tu ((cast_det_ne _ _).mp u)⟩,?_⟩
  change Set.range (B.c ∘ J) = R
  rw [he,e.surjective.range_comp,Subtype.range_coe]

theorem unit_read (i : Fin B.d) : D.read (D.b i) = Pi.single i 1 := by
  have e : red D.A⁻¹ * red D.A = 1 := by
    rw [← show red (D.A⁻¹ * D.A) = red D.A⁻¹ * red D.A from Matrix.map_mul ..,
      nonsing_inv_mul _ D.unit]
    simp [red]
  change red D.A⁻¹ *ᵥ (red D.A).col i = _
  rw [← col_mul_eq_mulVec_col,e]
  ext j
  simp [Matrix.one_apply,Pi.single_apply]

theorem rebuild (x : Bits (Fin B.d)) : (∑ i, D.read x i • D.b i) = x := by
  have e : red D.A * red D.A⁻¹ = 1 := by
    rw [← show red (D.A * D.A⁻¹) = red D.A * red D.A⁻¹ from Matrix.map_mul ..,
      mul_nonsing_inv _ D.unit]
    simp [red]
  suffices (∑ i, D.read x i • D.b i) = red D.A *ᵥ red D.A⁻¹ *ᵥ x by
    rw [this,mulVec_mulVec,e,one_mulVec]
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem support_iff {T : Set (Bits (Fin B.d))} (sub : T ⊆ Set.range D.b)
    (x : Bits (Fin B.d)) : x ∈ lin T ↔ ∀ i, D.read x i ≠ 0 → D.b i ∈ T := by
  constructor
  · intro h i hi
    by_contra ne
    have le : lin T ≤ LinearMap.ker ((LinearMap.proj i).comp D.read) := by
      apply Submodule.span_le.mpr
      intro y hy
      obtain ⟨j,rfl⟩ := sub hy
      have ij : i ≠ j := fun e ↦ ne (e.symm ▸ hy)
      exact LinearMap.mem_ker.mpr (show D.read (D.b j) i = 0 by
        rw [D.unit_read,Pi.single_eq_of_ne ij])
    exact hi (LinearMap.mem_ker.mp (le h))
  intro h
  rw [← D.rebuild x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases z : D.read x i = 0
  · rw [z,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h i z))

theorem unique {i j} (hi : D.b i ∈ B.V) (hj : D.b j ∈ B.V)
    {z} (hz : z ∈ B.V) (a : D.read z i ≠ 0) (b : D.read z j ≠ 0) : i = j :=
  B.conflict_mod D.A⁻¹ (basis_tu B.tu D.unit.ne_zero)
    hi hj hz (D.unit_read i) (D.unit_read j) a b

end Chart

end GroupOptimization.GeneralDeltaIP.Astra.Host
