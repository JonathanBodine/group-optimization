import GeneralDeltaChallenges.RegularShore
import GeneralDeltaChallenges.PathCube
import GeneralDeltaIP.BlockReplace.Support
import GeneralDeltaIP.Cost.Cut

/-! # Projecting and taking sections on fixed shores -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Binary Block.Replacement
open scoped Classical

variable {n : ℕ} {U : Space n} {S : Finset (Fin n)} {x : Fin n → ZMod 2}

theorem mem_lower : x ∈ lower U S ↔ x ∈ U ∧ ∀ i ∉ S, x i = 0 := by
  constructor
  · intro hx
    exact ⟨on_section U (↑S) hx,pad_on (↑S : Set (Fin n)) (sectionSpace U (↑S)) x hx⟩
  rintro ⟨hx,zero⟩
  exact mem_pad.mpr ⟨mem_sectionSpace.mpr ⟨x,hx,funext fun i ↦ zero i.val i.property,rfl⟩,zero⟩

theorem mem_upper : x ∈ upper U S ↔ ∃ y ∈ U, x = PathCube.keep S y := by
  change x ∈ pad (↑S) (project U (↑S)) ↔ _
  rw [mem_pad,mem_project]
  constructor
  · rintro ⟨⟨y,hy,eq⟩,zero⟩
    refine ⟨y,hy,?_⟩
    funext i
    unfold PathCube.keep
    split
    · next hi => exact (congrFun eq ⟨i,hi⟩).symm
    · next hi => exact zero i hi
  rintro ⟨y,hy,rfl⟩
  refine ⟨⟨y,hy,?_⟩,fun i hi ↦ ite_eq_right hi⟩
  funext i
  exact (ite_eq_left i.property).symm

theorem shores : Shores := by
  intro n U S
  refine ⟨pad_on (↑S : Set (Fin n)) (project U (↑S)),
    pad_on (↑S : Set (Fin n)) (sectionSpace U (↑S)),on_section U (↑S),?_,?_,?_⟩
  · intro x hx
    obtain ⟨mem,zero⟩ := mem_lower.mp hx
    refine mem_upper.mpr ⟨x,mem,?_⟩
    funext i
    by_cases hi : i ∈ S
    · exact (ite_eq_left hi).symm
    exact (zero i hi).trans (ite_eq_right hi).symm
  · rw [lower,upper,codimSum_cutSum,codimSum_self,add_zero,codimSum_section_project]
    rfl
  · intro reg
    exact ⟨(reg.project _).cutSum regular_bot,(reg.sectionSpace _).cutSum regular_bot⟩

theorem shoreCost : ShoreCost := by
  intro n U W S
  unfold lower upper
  rw [Finset.coe_compl,codimSum_cutSum,codimSum_cutSum,codimSum_self,codimSum_self,add_zero,add_zero]
  exact codimSum_section_project_le U W (↑S)

theorem shoreRestriction : ShoreRestriction := by
  intro n U S T sub
  have nested (y : Fin n → ZMod 2) : PathCube.keep T (PathCube.keep S y) = PathCube.keep T y := by
    funext i
    by_cases hi : i ∈ T
    · simp [PathCube.keep,hi,sub hi]
    simp [PathCube.keep,hi]
  constructor
  · ext x
    rw [mem_upper,mem_upper]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,hz,rfl⟩ := mem_upper.mp hy
      exact ⟨z,hz,nested z⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨_,mem_upper.mpr ⟨y,hy,rfl⟩,(nested y).symm⟩
  ext x
  simp only [mem_lower]
  exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,fun i hi ↦ h.2 i (mt (@sub i) hi)⟩,h.2⟩⟩

private theorem upperCost (U W : Space n) (S : Finset (Fin n)) :
    codimSum (upper U S) (upper W S) + codimSum (lower U Sᶜ) (lower W Sᶜ) ≤ codimSum U W := by
  simpa only [compl_compl,add_comm] using shoreCost U W Sᶜ

private theorem equal_of_zero {U W : Space n} (zero : codimSum U W = 0) : U = W :=
  (distance_eq_zero_iff _ _).mp (Nat.eq_zero_of_le_zero ((distance_le_codimSum _ _).trans_eq zero))

theorem decrease : Decrease := by
  intro n b U W S reg bound diff T sub
  obtain ⟨up,lo⟩ := (shores W T).2.2.2.2.2 reg
  obtain ⟨upU,loU⟩ := shoreRestriction U S T sub
  obtain ⟨upW,loW⟩ := shoreRestriction W S T sub
  by_cases h : upper U Sᶜ = upper W Sᶜ
  · have pos : codimSum (lower U Sᶜ) (lower W Sᶜ) ≠ 0 := fun z ↦ diff ⟨h,equal_of_zero z⟩
    have budget := (upperCost U W S).trans bound
    have cut := upperCost (upper U S) (upper W S) T
    rw [upU,upW] at cut
    exact .inl ((regularCost_le _ up).trans (by omega))
  have pos : codimSum (upper U Sᶜ) (upper W Sᶜ) ≠ 0 := fun z ↦ h (equal_of_zero z)
  have budget := (shoreCost U W S).trans bound
  have cut := shoreCost (lower U S) (lower W S) T
  rw [loU,loW] at cut
  exact .inr ((regularCost_le _ lo).trans (by omega))

end GroupOptimization.GeneralDeltaIP.RecoverRegular
