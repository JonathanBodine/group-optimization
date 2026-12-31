import GeneralDeltaIP.GridThinning.Basic

/-! # Essential positions of the masks on one circuit -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Function
open scoped Classical

namespace Thinning

variable {E T : Type} [Fintype E] [Fintype T] {C S : Set E} {M : T → Set E}
    {B : Set T} {b : ℕ}

theorem small (sub : S ⊆ C) (all : ∀ i ∈ B, splits S (M i)) (pos : 3 ≤ b)
    (many : b * 2^b ≤ B.ncard) (few : S.ncard < b) :
    ∃ Q ⊆ B, Q.ncard = b ∧ ConstantPair C M Q := by
  let code (i : T) := {x : S | x.val ∈ M i}
  have size : Fintype.card (Set S) * b ≤ B.ncard := by
    rw [Fintype.card_set,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) few.le)).trans many
  obtain ⟨Q,qb,count,k,color⟩ := common B code b size
  obtain ⟨i,hi⟩ := (Set.ncard_pos Q.toFinite).mp (by omega)
  obtain ⟨⟨x,xs,yes⟩,y,ys,no⟩ := all i (qb hi)
  refine ⟨Q,qb,count,x,sub xs,y,sub ys,fun eq ↦ no (eq ▸ yes),?_⟩
  intro j hj
  have same := (color i hi).trans (color j hj).symm
  have sameAt (z : S) : z.val ∈ M i ↔ z.val ∈ M j := Set.ext_iff.mp same z
  exact iff_of_true ((sameAt ⟨x,xs⟩).mp yes) (fun mem ↦ no ((sameAt ⟨y,ys⟩).mpr mem))

omit [Fintype T] in
theorem large (sub : S ⊆ C) (pos : 3 ≤ b) (big : b ≤ S.ncard)
    (unique : ∀ x : S, ∃ i ∈ B, ∀ y ∈ S, y ≠ x.val → (x.val ∈ M i ↔ y ∉ M i)) :
    ∃ Q ⊆ B, Q.ncard = b ∧ DistinctUnits C M Q := by
  choose f fb diff using unique
  have inj : Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have outside : ¬ S ⊆ {x.val,y.val} := by
      intro le
      have count := (Set.ncard_le_ncard le).trans (Set.ncard_insert_le _ _)
      rw [Set.ncard_singleton] at count
      omega
    obtain ⟨z,zs,miss⟩ := Set.not_subset.mp outside
    have xy := diff x y.val y.property (fun h ↦ ne h.symm)
    have xz := diff x z zs (fun h ↦ miss (.inl h))
    have yz := diff y z zs (fun h ↦ miss (.inr h))
    rw [eq] at xy xz
    tauto
  have count : b ≤ (Set.range f).ncard := by
    rw [Set.ncard_range_of_injective inj,Nat.card_coe_set_eq]
    exact big
  obtain ⟨Q,inside,size⟩ := Set.exists_subset_card_eq count
  obtain ⟨x₀,hx⟩ := (Set.ncard_pos S.toFinite).mp (by omega)
  let p : T → E := extend f Subtype.val (fun _ ↦ x₀)
  have read (x : S) : p (f x) = x.val := inj.extend_apply _ _ x
  have qb : Q ⊆ B := by
    intro i hi
    obtain ⟨x,rfl⟩ := inside hi
    exact fb x
  refine ⟨Q,qb,size,p,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,rfl⟩ := inside hi
    rw [read]
    exact sub x.property
  · intro i hi j hj eq
    obtain ⟨x,rfl⟩ := inside hi
    obtain ⟨y,rfl⟩ := inside hj
    rw [read,read] at eq
    exact congrArg f (Subtype.ext eq)
  intro i hi j hj ne
  obtain ⟨x,rfl⟩ := inside hi
  obtain ⟨y,rfl⟩ := inside hj
  rw [read,read]
  exact diff x y.val y.property (fun eq ↦ ne (congrArg f (Subtype.ext eq.symm)))

end Thinning

theorem oneSide : OneSide := by
  intro E T _ _ C M B b pos many proper
  let family := {S | S ⊆ C ∧ ∀ i ∈ B, Thinning.splits S (M i)}
  have start : C ∈ family := by
    refine ⟨Set.Subset.rfl,?_⟩
    intro i hi
    obtain ⟨⟨sub,miss⟩,x,hx⟩ := proper i hi
    exact ⟨⟨x,sub hx,hx⟩,Set.not_subset.mp miss⟩
  obtain ⟨S,⟨sub,all⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite ⟨_,start⟩
  rcases lt_or_ge S.ncard b with few|big
  · obtain ⟨Q,qb,num,pair⟩ := Thinning.small sub all pos many few
    exact ⟨Q,qb,num,true,pair⟩
  have unique (x : S) : ∃ i ∈ B, ∀ y ∈ S, y ≠ x.val → (x.val ∈ M i ↔ y ∉ M i) := by
    have fail : ¬ ∀ i ∈ B, Thinning.splits (S \ {x.val}) (M i) := by
      intro keep
      have strict : S \ {x.val} ⊂ S := ⟨Set.sdiff_subset,fun le ↦ (le x.property).2 rfl⟩
      exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,keep⟩)
    push Not at fail
    obtain ⟨i,hi,bad⟩ := fail
    exact ⟨i,hi,Thinning.essential (all i hi) bad⟩
  obtain ⟨Q,qb,num,units⟩ := Thinning.large sub pos big unique
  exact ⟨Q,qb,num,false,units⟩

end GroupOptimization.GeneralDeltaIP.Grid
