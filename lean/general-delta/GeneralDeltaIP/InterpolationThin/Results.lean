import GeneralDeltaChallenges.InterpolationPrepare
import GeneralDeltaIP.InterpolationPetals.Results
import GeneralDeltaIP.RepairTransport.Results

/-! # Avoiding prescribed coordinates in a family of disjoint errors -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair Function Module
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {f : J → Bits I}
    {X : Set J} {u : Bits I} {p : ℕ}

/-- At most one error per forbidden coordinate has to be discarded. -/
private theorem avoid_set (pet : petals f X u p) (C : Set I) :
    ∃ Y ⊆ X, X.ncard ≤ C.ncard + Y.ncard ∧
      ∀ i ∈ Y, ∀ a ∈ C, f i a = u a := by
  let D := {i ∈ X | ∃ a ∈ C, f i a ≠ u a}
  choose a mem diff using fun i : D ↦ i.property.2
  let pick : D → C := fun i ↦ ⟨a i,mem i⟩
  have inj : Injective pick := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    have same : a i = a j := congrArg Subtype.val eq
    have hit : a j ∈ support (f j.val - u) := sub_ne_zero.mpr (diff j)
    exact Set.disjoint_left.mp (pet.2 i i.property.1 j j.property.1 ne)
      (show a i ∈ support (f i.val - u) from sub_ne_zero.mpr (diff i)) (same.symm ▸ hit)
  have small : D.ncard ≤ C.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective pick inj
  have count := Set.ncard_sdiff_add_ncard_of_subset (show D ⊆ X from fun _ h ↦ h.1)
  exact ⟨X \ D,Set.sdiff_subset,by omega,fun _ hi a ha ↦
    by_contra fun ne ↦ hi.2 ⟨hi.1,a,ha,ne⟩⟩

theorem thinPetals : ThinPetals := by
  intro I J _ _ f R C X u p n pet width large
  obtain ⟨Y,sub,count,off⟩ := avoid_set pet C
  have many : 2^(R.ncard+1)*n < Y.ncard := by omega
  have keep (T : Set J) (inc : T ⊆ Y) : petals f T u p :=
    ⟨fun i hi ↦ pet.1 i (sub (inc hi)),fun i hi j hj ↦
      pet.2 i (sub (inc hi)) j (sub (inc hj))⟩
  by_cases one : p = 1
  · -- Encode the centre and the row readings at the unique error position.
    let shape (a : I) : Bits (Option R) := fun i ↦
      match i with
      | none => u a
      | some j => f j.val a
    let g (i : J) := ∑ a ∈ (support (f i - u)).toFinset, shape a
    have value (i) (hi : i ∈ Y) (a) (ha : a ∈ support (f i - u)) : g i = shape a := by
      obtain ⟨c,hc⟩ := Set.ncard_eq_one.mp ((pet.1 i (sub hi)).trans one)
      rw [hc] at ha
      have eq : a = c := ha
      simp [g,hc,eq]
    have few : (g '' Y).ncard ≤ 2^(R.ncard+1) := by
      apply (Set.ncard_le_ncard (Set.subset_univ _)).trans
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,
        Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    obtain ⟨T,inc,big,same⟩ := fiber Y g _ _ few many
    refine ⟨T,inc.trans sub,big,keep T inc,width,fun i hi ↦ off i (inc hi),?_⟩
    intro _ i hi j hj a ha b hb
    have eq := same i hi j hj
    rw [value i (inc hi) a ha,value j (inc hj) b hb] at eq
    exact ⟨congrFun eq none,fun l hl ↦ congrFun eq (some ⟨l,hl⟩)⟩
  have le : n ≤ 2^(R.ncard+1)*n := Nat.le_mul_of_pos_left n (by positivity)
  exact ⟨Y,sub,le.trans_lt many,keep Y Set.Subset.rfl,width,off,fun eq ↦ (one eq).elim⟩

theorem commonError : CommonError := by
  intro I J _ _ f X u p k V pet width rank fit large
  choose! g mem close using fit
  have few : (g '' X).ncard ≤ 2^k := by
    have inc : g '' X ⊆ (V : Set (Bits I)) := by
      rintro _ ⟨i,hi,rfl⟩
      exact mem i hi
    apply (Set.ncard_le_ncard inc).trans
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  obtain ⟨T,sub,big,same⟩ := fiber X g _ _ few large
  obtain ⟨j,hj⟩ := (Set.ncard_pos T.toFinite).mp (Nat.zero_lt_of_lt big)
  let e := g j
  have near (i) (hi : i ∈ T) : wt (f i - e) ≤ 2 := by
    unfold e
    rw [same j hj i hi]
    simpa [size,wt] using close i (sub hi)
  have small : wt (e - u) ≤ 4 := by
    have bound := size_sub Set.univ (f j - u) (f j - e)
    rw [sub_sub_sub_cancel_left] at bound
    simp only [size,Set.inter_univ] at bound
    change wt (e-u) ≤ wt (f j-u) + wt (f j-e) at bound
    rw [pet.1 j (sub hj)] at bound
    have := near j hj
    omega
  -- Among five disjoint errors, one avoids all positions of the common change.
  have rest : petals f T u p :=
    ⟨fun i hi ↦ pet.1 i (sub hi),fun i hi j hj ↦ pet.2 i (sub hi) j (sub hj)⟩
  obtain ⟨Y,inc,count,off⟩ := avoid_set rest (support (e-u))
  unfold wt at small
  obtain ⟨i,hi⟩ := (Set.ncard_pos Y.toFinite).mp (by omega)
  have dis : Disjoint (support (e-u)) (support (f i-u)) :=
    Set.disjoint_left.mpr fun a ha hit ↦ hit (sub_eq_zero.mpr (off i hi a ha))
  have union : support (e-u) ∪ support (f i-u) ⊆ support (f i-e) := by
    intro a ha zero
    have eq : f i a = e a := sub_eq_zero.mp zero
    have sameAt : a ∈ support (e-u) ↔ a ∈ support (f i-u) := by
      simp only [mem_support,Pi.sub_apply,eq]
    exact Set.disjoint_left.mp dis (ha.elim id sameAt.mpr) (ha.elim sameAt.mp id)
  refine ⟨e,mem j (sub hj),?_⟩
  have bound := (Set.ncard_le_ncard union).trans (near i (inc hi))
  rw [Set.ncard_union_eq dis] at bound
  rw [← pet.1 i (sub (inc hi))]
  exact bound

end GroupOptimization.GeneralDeltaIP.Interpolation
