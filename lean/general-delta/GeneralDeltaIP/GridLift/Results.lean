import GeneralDeltaChallenges.GridExchange
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.Trace.Basic

/-! # Lifting a minor across a change of shore

Partition the output labels by the shore supplying their coordinates.
The two lists of outputs can be joined precisely when their boundary
traces agree. Replacing the first list therefore preserves the minor.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Function
open scoped Classical

namespace Lift

variable {K X Y Z I : Type} [Field K] {H : Set I} {f : I → X ⊕ Y}
    {g : H → X} {h : ↥(Hᶜ : Set I) → Y}

theorem read_iff (A : Trace.Side K X Z) (B : Trace.Side K Y Z) (P : Set (X ⊕ Y))
    (left : ∀ i : H, f i = .inl (g i)) (right : ∀ i : ↥(Hᶜ : Set I), f i = .inr (h i))
    (x : I → K) : x ∈ pinRead (Trace.glue A B) P f ↔
      ∃ z, (x ∘ Subtype.val, z) ∈ outputs A (Sum.inl ⁻¹' P) g ∧
        (x ∘ Subtype.val, z) ∈ outputs B (Sum.inr ⁻¹' P) h := by
  rw [mem_pinRead]
  constructor
  · rintro ⟨w,hw,pin,rfl⟩
    obtain ⟨ha,hb,eq⟩ := Trace.mem_glue.mp hw
    refine ⟨_,⟨_,ha,fun i hi ↦ pin (.inl i) hi,?_,rfl⟩,
      ⟨_,hb,fun i hi ↦ pin (.inr i) hi,?_,eq.symm⟩⟩
    · exact funext fun i ↦ congrArg w (left i).symm
    exact funext fun i ↦ congrArg w (right i).symm
  rintro ⟨z,⟨a,ha,za,ra,ta⟩,⟨b,hb,zb,rb,tb⟩⟩
  refine ⟨Sum.elim a b,Trace.mem_glue_elim.mpr ⟨ha,hb,ta.trans tb.symm⟩,?_,?_⟩
  · rintro (i|i) hi
    · exact za i hi
    exact zb i hi
  funext i
  by_cases hi : i ∈ H
  · rw [comp_apply,left ⟨i,hi⟩]
    exact congrFun ra ⟨i,hi⟩
  rw [comp_apply,right ⟨i,hi⟩]
  exact congrFun rb ⟨i,hi⟩

theorem join (g : H → X) (h : ↥(Hᶜ : Set I) → Y) (ig : Injective g) (ih : Injective h) :
    ∃ f : I → X ⊕ Y, Injective f ∧ (∀ i : H, f i = .inl (g i)) ∧
      ∀ i : ↥(Hᶜ : Set I), f i = .inr (h i) := by
  let f (i : I) : X ⊕ Y := if hi : i ∈ H then .inl (g ⟨i,hi⟩) else .inr (h ⟨i,hi⟩)
  have left (i : H) : f i = .inl (g i) := dite_eq_left i.property
  have right (i : ↥(Hᶜ : Set I)) : f i = .inr (h i) := dite_eq_right i.property
  refine ⟨f,?_,left,right⟩
  intro i j eq
  by_cases hi : i ∈ H <;> by_cases hj : j ∈ H
  · rw [left ⟨i,hi⟩,left ⟨j,hj⟩] at eq
    exact congrArg Subtype.val (ig (Sum.inl.inj eq))
  · rw [left ⟨i,hi⟩,right ⟨j,hj⟩] at eq
    contradiction
  · rw [right ⟨i,hi⟩,left ⟨j,hj⟩] at eq
    contradiction
  rw [right ⟨i,hi⟩,right ⟨j,hj⟩] at eq
  exact congrArg Subtype.val (ih (Sum.inr.inj eq))

end Lift

theorem liftMinor : LiftMinor := by
  intro K X X' Y Z I _ A A' B V sub minor
  obtain ⟨P,f,inj,off,rfl⟩ := (readMinor _ _).mp minor
  let H := f ⁻¹' Set.range (Sum.inl : X' → X' ⊕ Y)
  have l (i : H) : ∃ x, f i = .inl x := by
    obtain ⟨x,eq⟩ := i.property
    exact ⟨x,eq.symm⟩
  have r (i : ↥(Hᶜ : Set I)) : ∃ y, f i = .inr y := by
    cases eq : f i with
    | inl x => exact (i.property ⟨x,eq.symm⟩).elim
    | inr y => exact ⟨y,rfl⟩
  choose g' left using l
  choose h right using r
  have ig' : Injective g' := by
    intro i j eq
    exact Subtype.ext (inj (by rw [left,left,eq]))
  have ih : Injective h := by
    intro i j eq
    exact Subtype.ext (inj (by rw [right,right,eq]))
  have data : outputs A' (Sum.inl ⁻¹' P) g' ∈ minorData I A' H :=
    ⟨_,g',ig',fun i ↦ show Sum.inl (g' i) ∉ P by rw [← left i]; exact off i,rfl⟩
  obtain ⟨R,g,ig,avoid,eq⟩ := sub H data
  obtain ⟨k,ik,lk,rk⟩ := Lift.join g h ig ih
  let Q : Set (X ⊕ Y) := {i | Sum.elim (· ∈ R) (fun y ↦ Sum.inr y ∈ P) i}
  refine (readMinor _ _).mpr ⟨Q,k,ik,?_,?_⟩
  · intro i
    by_cases hi : i ∈ H
    · rw [lk ⟨i,hi⟩]
      exact avoid ⟨i,hi⟩
    rw [rk ⟨i,hi⟩]
    change Sum.inr (h ⟨i,hi⟩) ∉ P
    rw [← right ⟨i,hi⟩]
    exact off i
  ext x
  rw [Lift.read_iff A B Q lk rk,Lift.read_iff A' B P left right,
    show Sum.inl ⁻¹' Q = R from rfl,eq]
  rfl

end GroupOptimization.GeneralDeltaIP.Grid
