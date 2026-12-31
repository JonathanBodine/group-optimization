import GeneralDeltaChallenges.CliqueTriple

/-! # Three scalar tests on a binary plane -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Module Relations

variable {M : Type}

/-- Three pointwise matches suffice for agreement at both generators.
If no single match suffices, the two errors at each generator cancel. -/
private theorem at_two (A : Set (Bits M →ₗ[ZMod 2] ZMod 2))
    (b : Bits M →ₗ[ZMod 2] ZMod 2) (y z : Bits M)
    (hy : ∃ a ∈ A, a y = b y) (hz : ∃ a ∈ A, a z = b z)
    (hs : ∃ a ∈ A, a (y+z) = b (y+z)) :
    ∃ a ∈ A, ∃ c ∈ A, ∃ d ∈ A, (a+c+d) y = b y ∧ (a+c+d) z = b z := by
  by_cases both : ∃ a ∈ A, a y = b y ∧ a z = b z
  · obtain ⟨a,ha,ay,az⟩ := both
    exact ⟨a,ha,a,ha,a,ha,by simp [CharTwo.add_self_eq_zero,ay,az]⟩
  obtain ⟨a,ha,ay⟩ := hy
  obtain ⟨c,hc,cz⟩ := hz
  obtain ⟨d,hd,ds⟩ := hs
  rw [map_add,map_add] at ds
  have az : a z ≠ b z := fun h ↦ both ⟨a,ha,ay,h⟩
  have cy : c y ≠ b y := fun h ↦ both ⟨c,hc,h,cz⟩
  have dy : d y ≠ b y := by
    intro h
    rw [h] at ds
    exact both ⟨d,hd,h,add_left_cancel ds⟩
  have dz : d z ≠ b z := by
    intro h
    rw [h] at ds
    exact both ⟨d,hd,add_right_cancel ds,h⟩
  have eq : ∀ s t u : ZMod 2, s ≠ u → t ≠ u → s = t := by decide
  refine ⟨a,ha,c,hc,d,hd,?_,?_⟩
  · rw [LinearMap.add_apply,LinearMap.add_apply,ay,eq _ _ _ dy cy,
      add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [LinearMap.add_apply,LinearMap.add_apply,cz,eq _ _ _ dz az,
    add_comm (a z),add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem threeTests : ThreeTests := by
  intro M _ Y A b dim nonempty matchAt
  have test (y : Y) : ∃ a ∈ A, a y = b y := by
    by_cases zero : y.val = 0
    · obtain ⟨a,ha⟩ := nonempty
      exact ⟨a,ha,by rw [zero,map_zero,map_zero]⟩
    exact matchAt _ y.property zero
  let basis := finBasis (ZMod 2) Y
  let v (i : ℕ) : Y := if h : i < finrank (ZMod 2) Y then basis ⟨i,h⟩ else 0
  obtain ⟨a,ha,c,hc,d,hd,first,second⟩ :=
    at_two A b (v 0) (v 1) (test _) (test _) (test (v 0 + v 1))
  have agree : (a+c+d).comp Y.subtype = b.comp Y.subtype := by
    apply basis.ext
    intro i
    have hv : v i.val = basis i := dite_eq_left i.isLt
    rw [← hv]
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h|h
    · rw [h]; exact first
    rw [h]; exact second
  refine ⟨![a,c,d],?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hc
    exact hd
  intro y hy
  rw [Fin.sum_univ_three]
  exact DFunLike.congr_fun agree (⟨y,hy⟩ : Y)

end GroupOptimization.GeneralDeltaIP.Clique
