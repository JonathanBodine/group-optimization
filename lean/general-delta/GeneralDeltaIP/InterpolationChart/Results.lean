import GeneralDeltaChallenges.InterpolationCoordinates
import GeneralDeltaIP.RepairCorrection.Results
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairUnits.Results

/-! # Physical charts and their marked unit rows -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair
open scoped Classical

variable {E M : Type} {W : Space E} {D : Set E} {x : Bits E} {i : E}

/-- A physical chart of a graph is exactly a chart of its domain. -/
private theorem chart_display (Y : Bits E →ₗ[ZMod 2] Bits M) :
    chart (display W Y) (Sum.inl '' D) ↔ chart W D := by
  obtain ⟨inj,_,_,mem⟩ := displaySpec W Y
  have lift (z) (hz : z ∈ W) : Sum.elim z (Y z) ∈ display W Y :=
    (mem _).mpr ⟨hz,rfl⟩
  constructor
  · rintro ⟨detect,free⟩
    constructor
    · intro z hz zero
      have gone : Sum.elim z (Y z) = 0 := by
        apply detect _ (lift z hz)
        rintro _ ⟨a,ha,rfl⟩
        exact zero a ha
      exact funext fun a ↦ congrFun gone (.inl a)
    intro z
    obtain ⟨y,hy,eq⟩ := free (Sum.elim z 0)
    exact ⟨_,((mem _).mp hy).1,fun a ha ↦ eq _ ⟨a,ha,rfl⟩⟩
  rintro ⟨detect,free⟩
  constructor
  · intro y hy zero
    apply inj hy (display W Y).zero_mem
    rw [map_zero]
    exact detect _ ((mem _).mp hy).1 (fun a ha ↦ zero _ ⟨a,ha,rfl⟩)
  intro y
  obtain ⟨z,hz,eq⟩ := free (phys E M y)
  refine ⟨_,lift z hz,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact eq a ha

private theorem unit_display (Y : Bits E →ₗ[ZMod 2] Bits M) (h : release W D i x) :
    release (display W Y) (Sum.inl '' D) (.inl i) (Sum.elim x (Y x)) := by
  refine ⟨((displaySpec W Y).2.2.2 _).mpr ⟨h.1,rfl⟩,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  simpa using h.2 j hj

/-- The same correcting subspace works for the table of the graph and
for the images under the displayed map of the domain's unit rows. -/
theorem chartTable : ChartTable := by
  intro E M _ _ W Y k
  constructor
  · intro cost D base v idn
    obtain ⟨F,rank,edit⟩ := cost (Sum.inl '' D) (Set.image_subset_range _ _)
      ((chart_display (W := W) (D := D) Y).mpr base)
    refine ⟨F,rank,?_⟩
    intro i hi
    have correction := edit (.inl i) ⟨i,hi,rfl⟩ (Sum.elim (v i) (Y (v i)))
      (unit_display Y (idn.2 i hi))
    exact correction
  intro cost B sub base
  obtain ⟨D,rfl⟩ : ∃ D : Set E, (Sum.inl : E → E ⊕ M) '' D = B :=
    ⟨Sum.inl ⁻¹' B,Set.image_preimage_eq_of_subset sub⟩
  have dom := (chart_display (W := W) (D := D) Y).mp base
  choose! v mem unit using (onUnits W D).mp dom.2
  have idn : IdentityRows W D v := ⟨dom,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  obtain ⟨F,rank,edit⟩ := cost D dom v idn
  refine ⟨F,rank,?_⟩
  rintro _ ⟨i,hi,rfl⟩ y rel
  have row := unit_display Y (idn.2 i hi)
  have eq := base.1.agree rel.1 row.1 (fun j hj ↦ (rel.2 j hj).trans (row.2 j hj).symm)
  rw [eq]
  exact edit i hi

end GroupOptimization.GeneralDeltaIP.Interpolation
