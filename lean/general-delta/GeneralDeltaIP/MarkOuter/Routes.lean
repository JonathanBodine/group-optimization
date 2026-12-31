import GeneralDeltaChallenges.MarkOuter
import GeneralDeltaIP.MarkInside.Basic
import GeneralDeltaIP.MarkArms.Results

/-! # Trimming the final line vertex from each of the exterior arms -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Outer

open Finset Function
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {D Y : Set ι} {m : ℕ} {l : Fin m → V}

theorem off (line : Line G Dᶜ l) (safe : Disjoint (Set.range l) (border G D))
    (size : 2 ≤ m) : Disjoint (Set.range l) (touches G D) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ h
  refine Set.disjoint_left.mp safe ⟨i,rfl⟩ ⟨h,?_⟩
  by_cases step : i.val + 1 < m
  · exact (line.2 i ⟨_,step⟩ rfl).touches.1
  exact (line.2 ⟨i.val - 1,by omega⟩ i (by simp; omega)).touches.2

theorem routes [Fintype V] (line : Line G Dᶜ l) (safe : Disjoint (Set.range l) (border G D))
    (many : 2 ≤ Fintype.card ↥(doors G Y D))
    (esc : Escape G Dᶜ (border G Y) (doors G Y D) (Set.range l) ∅
      (Fintype.card ↥(doors G Y D))) :
    ∃ f J, Routes G Y D l f J := by
  have val : Set.range (Subtype.val : ↥(doors G Y D) → V) = doors G Y D :=
    Subtype.range_coe
  have away : Disjoint (doors G Y D) (border G Y) :=
    Set.disjoint_left.mpr fun _ h ↦ h.2
  obtain ⟨y,A,path,apart,_⟩ := arms G Dᶜ (border G Y) (Set.range l) ∅
    (Subtype.val : ↥(doors G Y D) → V) Subtype.val_injective (by simp)
    (by rwa [val]) (by rwa [val])
  have hitLine (i) : ∃ j, l j = y i := by
    change y i ∈ Set.range l
    simpa using (path i).2.2.1
  choose f eq using hitLine
  have inj : Injective f := by
    intro i j same
    by_contra ne
    have h : y i = y j := (eq i).symm.trans ((congrArg l same).trans (eq j))
    exact Set.disjoint_left.mp (apart i j ne) (path i).1.finish (h.symm ▸ (path j).1.finish)
  have long := many.trans (Fintype.card_le_of_injective f inj)
  rw [Fintype.card_fin] at long
  refine ⟨f,fun i ↦ A i \ {y i},line,off line safe long,inj,?_,?_⟩
  · intro i
    obtain ⟨arm,avoid,_,last⟩ := path i
    have ne : i.val ≠ y i := fun h ↦ Set.disjoint_left.mp safe ⟨_,eq i⟩ (h ▸ i.property.1)
    refine ⟨arm.short,⟨arm.start,ne⟩,?_,?_,?_⟩
    · rintro v ⟨hv,hit⟩
      have b : v ∈ border G D :=
        ⟨hit,arm.inside Set.Subset.rfl i.property.1.2 hv.1⟩
      let j : ↥(doors G Y D) := ⟨v,b,Set.disjoint_left.mp avoid hv.1⟩
      have same : i = j := by
        by_contra diff
        exact Set.disjoint_left.mp (apart i j diff) hv.1 (path j).1.start
      exact congrArg Subtype.val same.symm
    · exact Set.disjoint_left.mpr fun v hv hit ↦ hv.2 (last v hv.1 (.inl hit))
    rw [eq]
    exact arm.last ne
  exact fun i j ne ↦ (apart i j ne).mono Set.sdiff_subset Set.sdiff_subset

end GroupOptimization.GeneralDeltaIP.Mark.Outer
