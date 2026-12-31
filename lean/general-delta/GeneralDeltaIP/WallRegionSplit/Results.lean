import GeneralDeltaChallenges.WallRegionSplit
import GeneralDeltaIP.DeviceWords.Basic
import GeneralDeltaIP.Binary.Projection

/-! # Shore separation, duality and the components of the supported pieces -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations Block Clique Focus
open scoped Classical

variable {E : Type}

private theorem dual_closed [Fintype E] {U : Space E} {S : Set E} (closed : ClosedOn U S) :
    ClosedOn (dual U) S := by
  intro x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Device.Words.dot]
  exact mem_dual.mp hx _ (closed y hy)

/-- Pinning the complement before restricting to a set converts a
supported split into closure under the corresponding indicator. -/
private theorem section_closed {U : Space E} {S T : Set E} (split : Splits U S T) :
    ClosedOn (sectionSpace U (S ∪ T)) (Subtype.val ⁻¹' S) := by
  intro x hx
  obtain ⟨y,hy,zero,rfl⟩ := mem_sectionSpace.mp hx
  refine mem_sectionSpace.mpr ⟨S.indicator y,
    split y hy (fun e he ↦ congrFun zero ⟨e,he⟩),?_,?_⟩
  · funext i
    exact Set.indicator_of_notMem (show i.val ∉ S from fun h ↦ i.property (.inl h)) y
  funext i
  by_cases h : i.val ∈ S <;> simp [restrictCoords,Set.indicator,h]

theorem dualSplit : DualSplit := by
  intro E _ U S T dis
  constructor
  · intro apart z hz off
    refine mem_dual.mpr fun x hx ↦ ?_
    obtain ⟨y,hy,same,zero⟩ := apart x hx
    refine Eq.trans ?_ (mem_dual.mp hz y hy)
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · rw [same i hi,Set.indicator_of_mem hi]
    rw [Set.indicator_of_notMem hi,mul_zero]
    by_cases ht : i ∈ T
    · rw [zero i ht,zero_mul]
    rw [off i (by simp [hi,ht]),mul_zero]
  intro split x hx
  have closed := dual_closed (section_closed split)
  rw [← dual_project,dual_dual] at closed
  obtain ⟨y,hy,eq⟩ := mem_project.mp (closed _ (mem_project.mpr ⟨x,hx,rfl⟩))
  refine ⟨y,hy,?_,?_⟩
  · intro e he
    let i : ↥(S ∪ T) := ⟨e,.inl he⟩
    exact (congrFun eq i).trans (Set.indicator_of_mem
      (show i ∈ Subtype.val ⁻¹' S from he) _)
  intro e he
  let i : ↥(S ∪ T) := ⟨e,.inr he⟩
  exact (congrFun eq i).trans (Set.indicator_of_notMem
    (show i ∉ Subtype.val ⁻¹' S from Set.disjoint_right.mp dis he) _)

theorem uncut : Uncut := by
  intro E J _ U z clean c S T eq split live
  have sub : S ⊆ fiber z c := eq ▸ Set.subset_union_left
  obtain ⟨e,he⟩ := live
  have comp := clean e
  rw [show z e = c from sub he] at comp
  apply comp.2.2 S sub ⟨e,he⟩
  apply dual_closed
  intro x hx
  have mem : S.indicator x ∈ U := by
    have h := split ((fiber z c).indicator x) (hx {c}) (fun i hi ↦
      Set.indicator_of_notMem (show i ∉ fiber z c from eq ▸ hi) x)
    have same : S.indicator ((fiber z c).indicator x) = S.indicator x := by
      funext i
      by_cases hi : i ∈ S
      · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi,Set.indicator_of_mem (sub hi)]
      simp [hi]
    rwa [same] at h
  intro B
  have mask : (z ⁻¹' B).indicator (S.indicator x) = if c ∈ B then S.indicator x else 0 := by
    funext i
    by_cases hi : i ∈ S
    · simp [Set.indicator,hi,show z i = c from sub hi,ite_apply]
    simp [Set.indicator,hi,ite_apply]
  rw [mask]
  split
  · exact mem
  exact U.zero_mem

end GroupOptimization.GeneralDeltaIP.WallRegion
