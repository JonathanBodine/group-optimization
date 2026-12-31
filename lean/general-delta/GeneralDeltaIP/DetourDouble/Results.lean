import GeneralDeltaChallenges.DetourCount
import GeneralDeltaIP.SwitchSparse.Results

/-! # Counting the columns left after removing the template supports -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Function Relations Switch
open scoped Classical

/-- Each column needs two rows, and no row can serve two columns. -/
theorem doubleCount : DoubleCount := by
  intro I V _ _ A S thin test
  have two (v : S) : ∃ i j, A i v ≠ 0 ∧ A j v ≠ 0 ∧ i ≠ j := by
    obtain ⟨live,even⟩ := test v v.property
    obtain ⟨i,hi⟩ := Function.ne_iff.mp live
    change A i v ≠ 0 at hi
    by_contra! alone
    have van (j) (ne : j ≠ i) : A j v = 0 := by
      by_contra nz
      exact ne (alone i j hi nz).symm
    exact hi ((Fintype.sum_eq_single i van).symm.trans even)
  choose i j a b ne using two
  let f (x : S × Bool) := if x.2 then i x.1 else j x.1
  have hit (x : S × Bool) : A (f x) x.1 ≠ 0 := by
    unfold f
    split
    · exact a _
    exact b _
  have inj : Injective f := by
    intro x y eq
    have same : x.1 = y.1 := by
      apply Subtype.ext
      exact Set.ncard_le_one_iff_subsingleton.mp (thin (f x))
        ⟨x.1.property,hit x⟩ ⟨y.1.property,by rw [eq]; exact hit y⟩
    rcases x with ⟨v,c⟩
    rcases y with ⟨w,d⟩
    change v = w at same
    subst w
    cases c <;> cases d <;> simp [f,ne v,(ne v).symm] at eq ⊢
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_bool,← Nat.card_eq_fintype_card (α := ↥S),
    Nat.card_coe_set_eq,mul_comm] at bound
  exact bound

private theorem supports_bound {I V : Type} [Fintype I] [Fintype V] {A : I → Bits V}
    {S : Set V} {n : ℕ} (thin : Thin A S n) (D : Set I) :
    (⋃ j ∈ D, {v ∈ S | A j v ≠ 0}).ncard ≤ D.ncard * n := by
  induction D, Set.toFinite D using Set.Finite.induction_on with
  | empty => simp
  | @insert i D fresh _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.succ_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (thin i) ih)

theorem binaryLimit : BinaryLimit := by
  intro p n
  obtain ⟨h,l,bound⟩ := interiorBound p
  refine ⟨h,2*(l+l+l*n),?_⟩
  intro E V I _ _ _ a z A S even mobile no thin test
  obtain ⟨D,X,Y,best⟩ := Switch.choose A S
  obtain ⟨x,y,dis,ia,ib⟩ := best.1
  have inj : Injective (Subtype.val : D → I) := Subtype.val_injective
  have rich : Rich (A ∘ (Subtype.val : D → I)) S :=
    ⟨X,Y,x,y,dis,fun i j eq ↦ inj (ia i.property j.property eq),
      fun i j eq ↦ inj (ib i.property j.property eq)⟩
  have size := bound a z (A ∘ (Subtype.val : D → I)) S (fun i ↦ even i.val) mobile
    (fun minor ↦ no ((rowMinor _ _ A Subtype.val inj).trans minor)) rich
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at size
  let B := X ∪ Y ∪ (⋃ j ∈ D, {v ∈ S | A j v ≠ 0})
  have small : B.ncard ≤ l+l+l*n :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add (best.2.1.trans size)
        (best.2.2.1.trans size))) ((supports_bound thin D).trans (Nat.mul_le_mul_right n size)))
  have one : Thin A (S \ B) 1 := by
    intro i
    obtain ⟨j,hj,good⟩ := templates _ _ _ _ _ best i
    refine (Set.ncard_le_ncard ?_).trans good
    rintro v ⟨⟨hv,out⟩,nz⟩
    refine ⟨⟨hv,fun hit ↦ out (.inl hit)⟩,?_⟩
    intro eq
    exact out (.inr (Set.mem_biUnion hj ⟨hv,eq ▸ nz⟩))
  have count := doubleCount A _ one (fun v hv ↦ test v hv.1)
  have cover : S ⊆ (S \ B) ∪ B := by
    intro v hv
    by_cases hit : v ∈ B
    · exact .inr hit
    exact .inl ⟨hv,hit⟩
  have := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  omega

end GroupOptimization.GeneralDeltaIP.Detour
