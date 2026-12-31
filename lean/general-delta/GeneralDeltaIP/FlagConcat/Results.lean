import GeneralDeltaChallenges.FlagConcat
import GeneralDeltaIP.Flags.Counting

/-! # Concatenating a projection flag and a section flag

Read the projection flag first. Its last set pins the whole first shore
for each layer of the section flag. Restriction to the original labels of
each layer therefore recovers its graded space.
-/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary Replication Finset
open scoped Classical

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- A layer on surviving coordinates has the inherited pins in both endpoints. -/
private theorem liftBad {T : Set ι} (P : Set ι) (dis : ∀ i : T, i.val ∉ P)
    (V : Submodule (ZMod 2) (T → ZMod 2))
    (mem : ∀ y, y ∈ V ↔ ∃ x ∈ U, (∀ i ∈ P, x i = 0) ∧ restrictCoords (ZMod 2) T x = y)
    {A B : Set T} (h : ¬ Regular (grade V A B)) :
    ¬ Regular (grade U (P ∪ Subtype.val '' A) (P ∪ Subtype.val '' B)) := by
  let X := P ∪ Subtype.val '' A
  let Y := P ∪ Subtype.val '' B
  let f : ↥(B \ A) → ↥(Y \ X) := fun i ↦
    ⟨i.val.val, .inr ⟨i.val,i.2.1,rfl⟩, by
      rintro (hp | ⟨j,hj,he⟩)
      · exact dis i.val hp
      exact i.2.2 ((Subtype.ext he : j = i.val) ▸ hj)⟩
  have eq : grade V A B = copies (grade U X Y) f := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hA,hyz⟩ := mem_grade.mp hz
      obtain ⟨x,hx,hP,rfl⟩ := (mem y).mp hy
      refine mem_copies.mpr ⟨restrictCoords _ (Y \ X) x, mem_grade.mpr
        ⟨x,hx,?_,fun _ ↦ rfl⟩,funext hyz⟩
      rintro i (hp | ⟨j,hj,rfl⟩)
      · exact hP i hp
      exact hA j hj
    intro hz
    obtain ⟨w,hw,rfl⟩ := mem_copies.mp hz
    obtain ⟨x,hx,hX,hxw⟩ := mem_grade.mp hw
    exact mem_grade.mpr ⟨_, (mem _).mpr ⟨x,hx,fun i hi ↦ hX i (.inl hi),rfl⟩,
      fun j hj ↦ hX _ (.inr ⟨j,hj,rfl⟩),fun i ↦ hxw (f i)⟩
  intro hr
  exact h (eq.symm ▸ Replication.regular f hr)

theorem concat : Concat := by
  intro ι _ U S
  obtain ⟨k,F,hk,mF,zF,tF,cF⟩ := nonregularity_mem (project U S)
  obtain ⟨l,G,_,mG,zG,tG,cG⟩ := nonregularity_mem (sectionSpace U Sᶜ)
  let H := fun i ↦ Subtype.val '' F i ∪ Subtype.val '' G (i-k)
  have mH : Monotone H := fun _ _ hij ↦ Set.union_subset_union
    (Set.image_mono (mF hij)) (Set.image_mono (mG (Nat.sub_le_sub_right hij _)))
  have left (i) (hi : i ≤ k) : H i = ∅ ∪ Subtype.val '' F i := by
    simp [H,Nat.sub_eq_zero_of_le hi,zG]
  have right (i) : H (k+i) = S ∪ Subtype.val '' G i := by
    have top : F (k+i) = Set.univ :=
      Set.eq_univ_of_univ_subset (tF ▸ mF (Nat.le_add_right k i))
    simp [H,top]
  have zero : H 0 = ∅ := by simp [left _ (Nat.zero_le k),zF]
  have top : H (k+l) = Set.univ := by
    simp [right,tG]
    exact Set.union_compl_self S
  let L := bad (project U S) F k
  let R := bad (sectionSpace U Sᶜ) G l
  have lt {i} (hi : i ∈ L) : i < k := mem_range.mp (mem_filter.mp hi).1
  have dis : Disjoint L (R.image (k + ·)) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (lt hj).not_ge (Nat.le_add_right k i)
  have sub : L ∪ R.image (k + ·) ⊆ bad U H (k+l) := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · have hi := lt h
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      rw [left i hi.le, left (i+1) hi]
      apply liftBad U ∅ (fun _ ↦ Set.notMem_empty _) (project U S) _ (mem_filter.mp h).2
      intro y
      simp [mem_project]
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hjl := mem_range.mp (mem_filter.mp hj).1
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [right,add_assoc,right]
    apply liftBad U S (fun i ↦ i.property) (sectionSpace U Sᶜ) _ (mem_filter.mp hj).2
    intro y
    rw [mem_sectionSpace]
    simp only [compl_compl,funext_iff,restrictCoords_apply,Pi.zero_apply,Subtype.forall]
  have bound := (card_le_card sub).trans (bad_le U (by omega) mH zero top)
  have inj : Function.Injective (k + ·) := fun _ _ h ↦ Nat.add_left_cancel h
  rw [card_union_of_disjoint dis, card_image_of_injective _ inj] at bound
  rw [← cF,← cG]
  exact bound

end GroupOptimization.GeneralDeltaIP.Flag
