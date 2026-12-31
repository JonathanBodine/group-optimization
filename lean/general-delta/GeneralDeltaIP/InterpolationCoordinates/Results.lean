import GeneralDeltaChallenges.InterpolationCoordinates
import GeneralDeltaIP.RepairCoeffs.Results
import GeneralDeltaIP.RepairCorrection.Results

/-! # Lifting even mark rows through the transpose of a boundary map -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair Binary Matrix

private theorem even_range {M : Type} [Fintype M] {d δ : Bits M →ₗ[ZMod 2] Bits M}
    (adj : transposes d δ) (kernel : constantsOnly d) (y : Bits M)
    (total : (∑ i, y i) = 0) : y ∈ LinearMap.range δ := by
  rw [← dual_dual (LinearMap.range δ)]
  refine mem_dual.mpr fun x hx ↦ ?_
  have zero : d x = 0 := by
    apply dotProduct_eq_zero
    intro z
    rw [dotProduct_comm, ← adj]
    exact mem_dual.mp hx _ ⟨z, rfl⟩
  obtain ⟨c, eq⟩ := kernel x zero
  simp only [dotProduct, eq, ← Finset.mul_sum, total, mul_zero]

theorem putCoordinates : PutCoordinates := by
  intro E M _ _ Q d δ full adj kernel shift free
  obtain ⟨_, even, faithful⟩ := coeffBasics Q Set.univ
  simp only [coeff, Set.compl_univ, Set.image_empty, cut_empty] at even faithful
  obtain ⟨g, eq, _⟩ :=
    mapCorrection ⊥ 0 (dual Q) (dual Q) _ le_rfl le_rfl (faithful free)
  let W := domain (dual Q)
  have mem := (displaySpec W g).2.2.2
  have range (x : Bits E) (hx : x ∈ W) : g x ∈ LinearMap.range δ := by
    have hit : Sum.elim x (g x) ∈ dual Q := eq.symm ▸
      (show Sum.elim x (g x) ∈ display W g from (mem _).mpr ⟨hx, rfl⟩)
    exact even_range adj kernel (g x) (even shift _ hit)
  obtain ⟨lift, right⟩ :=
    δ.rangeRestrict.exists_rightInverse_of_surjective δ.range_rangeRestrict
  obtain ⟨p, agree⟩ := lift.exists_extend
  let H := p.comp g
  have value (x : Bits E) (hx : x ∈ W) : (δ.comp H) x = g x := by
    let y : LinearMap.range δ := ⟨g x, range x hx⟩
    have matchLift : p (g x) = lift y := DFunLike.congr_fun agree y
    change δ (p (g x)) = g x
    rw [matchLift]
    exact congrArg Subtype.val (DFunLike.congr_fun right y)
  refine ⟨H, full, adj, eq.trans ?_⟩
  ext x
  rw [mem, (displaySpec W (δ.comp H)).2.2.2]
  exact ⟨fun h ↦ ⟨h.1, h.2.trans (value _ h.1).symm⟩,
    fun h ↦ ⟨h.1, h.2.trans (value _ h.1)⟩⟩

end GroupOptimization.GeneralDeltaIP.Interpolation
