import GeneralDeltaChallenges.Flags
import GeneralDeltaIP.Regularity.Closure
import GeneralDeltaIP.Replication.Read

/-! # Nested graded minors

The labels in a second grade are nested subtypes. We explicitly pull back
along their original names so that regularity is independent of indexing.
-/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary Replication

section

variable {ι K : Type} [Field K] {U : Submodule K (ι → K)} {A B : Set ι}

theorem mem_grade {y : ↥(B \ A) → K} :
    y ∈ grade U A B ↔ ∃ x ∈ U, (∀ i ∈ A, x i = 0) ∧ ∀ i : ↥(B \ A), x i = y i := by
  constructor
  · rintro ⟨x,⟨hx,hA⟩,rfl⟩
    exact ⟨x,hx,fun i hi ↦ congrFun (LinearMap.mem_ker.mp hA) ⟨i,hi⟩,fun _ ↦ rfl⟩
  rintro ⟨x,hx,hA,hxy⟩
  exact ⟨x,⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ hA _ i.property)⟩,funext hxy⟩

/-- Restrict to B, then contract A, retaining the original labels. -/
theorem grade_eq_section_project (U : Submodule K (ι → K)) (hAB : A ⊆ B) :
    grade U A B = copies (sectionSpace (project U B) {i : B | i.val ∉ A})
      (fun i : ↥(B \ A) ↦ ⟨⟨i.val,i.2.1⟩,i.2.2⟩) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,hA,hxy⟩ := mem_grade.mp hy
    refine mem_copies.mpr ⟨_,mem_sectionSpace.mpr
      ⟨_,mem_project.mpr ⟨x,hx,rfl⟩,?_,rfl⟩,funext hxy⟩
    exact funext fun i ↦ hA _ (not_not.mp i.property)
  intro hy
  obtain ⟨v,hv,rfl⟩ := mem_copies.mp hy
  obtain ⟨z,hz,ha,rfl⟩ := mem_sectionSpace.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_project.mp hz
  refine mem_grade.mpr ⟨x,hx,fun i hi ↦ ?_,fun _ ↦ rfl⟩
  exact congrFun ha ⟨⟨i,hAB hi⟩,fun hn ↦ hn hi⟩

variable {X Y : Set ι}

/-- Read an inner layer using the labels of the original space. -/
def inner (hAX : A ⊆ X) (hYB : Y ⊆ B) (i : ↥(Y \ X)) :
    ↥(((Subtype.val : ↥(B \ A) → ι) ⁻¹' Y) \ (Subtype.val ⁻¹' X)) :=
  ⟨⟨i.val,hYB i.2.1,fun h ↦ i.2.2 (hAX h)⟩,i.2.1,i.2.2⟩

theorem grade_eq_nested (U : Submodule K (ι → K))
    (hAX : A ⊆ X) (hXY : X ⊆ Y) (hYB : Y ⊆ B) :
    grade U X Y =
      copies (grade (grade U A B) (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y))
        (inner hAX hYB) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,hX,hxz⟩ := mem_grade.mp hz
    have h₁ : restrictCoords K (B \ A) x ∈ grade U A B :=
      mem_grade.mpr ⟨x,hx,fun i hi ↦ hX i (hAX hi),fun _ ↦ rfl⟩
    refine mem_copies.mpr ⟨_,mem_grade.mpr
      ⟨_,h₁,fun i hi ↦ hX _ hi,fun _ ↦ rfl⟩,funext hxz⟩
  intro hz
  obtain ⟨v,hv,rfl⟩ := mem_copies.mp hz
  obtain ⟨w,hw,hX,he⟩ := mem_grade.mp hv
  obtain ⟨x,hx,hA,hxw⟩ := mem_grade.mp hw
  refine mem_grade.mpr ⟨x,hx,fun i hi ↦ ?_,fun i ↦ ?_⟩
  · by_cases ha : i ∈ A
    · exact hA i ha
    let j : ↥(B \ A) := ⟨i,hYB (hXY hi),ha⟩
    exact (hxw j).trans (hX j hi)
  exact (hxw _).trans (he (inner hAX hYB i))

end

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2)) {A B X Y : Set ι}

theorem regular_grade_of_regular_project [Fintype ι] (hAB : A ⊆ B)
    (h : Regular (project U B)) : Regular (grade U A B) := by
  classical
  rw [grade_eq_section_project U hAB]
  exact Replication.regular _ (h.sectionSpace _)

theorem regular_grade [Fintype ι] (hAB : A ⊆ B) (h : Regular U) : Regular (grade U A B) :=
  regular_grade_of_regular_project U hAB (h.project _)

/-- Nonregularity persists when viewing a layer inside any larger interval. -/
theorem nonregular_grade_grade (hAX : A ⊆ X) (hXY : X ⊆ Y) (hYB : Y ⊆ B)
    (h : ¬ Regular (grade U X Y)) :
    ¬ Regular (grade (grade U A B) (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y)) := by
  intro hr
  apply h
  rw [grade_eq_nested U hAX hXY hYB]
  exact Replication.regular _ hr

theorem nonregular_superinterval [Fintype ι] (hAX : A ⊆ X) (hXY : X ⊆ Y) (hYB : Y ⊆ B)
    (h : ¬ Regular (grade U X Y)) : ¬ Regular (grade U A B) := by
  classical
  exact fun hr ↦ nonregular_grade_grade U hAX hXY hYB h
    (regular_grade _ (Set.preimage_mono hXY) hr)

end GroupOptimization.GeneralDeltaIP.Flag
