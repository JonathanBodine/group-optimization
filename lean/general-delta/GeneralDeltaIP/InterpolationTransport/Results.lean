import GeneralDeltaChallenges.InterpolationUniform
import GeneralDeltaIP.RepairTable.Results

/-! # Transporting row approximations between charts -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Module Binary Function Relations PairRepair
open scoped Classical

/-- Both charts have the dimension of the same space. Match their
differences arbitrarily and keep all shared coordinates fixed. -/
theorem relabel : Relabel := by
  intro J _ W D R hd hr
  have count (B : Set J) (h : chart W B) : B.ncard = finrank (ZMod 2) W :=
    ((rankRules W B).2.1.mp h.2).symm.trans ((rankRules W B).1.mp h.1)
  have size : R.ncard = D.ncard := (count R hr).trans (count D hd).symm
  have diff : (R \ D).ncard = (D \ R).ncard := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard R D
    rw [Set.inter_comm,size] at h
    exact Nat.add_left_cancel (h.trans (Set.ncard_inter_add_ncard_sdiff_eq_ncard D R).symm)
  let e : ↥(R \ D) ≃ ↥(D \ R) := Fintype.equivOfCardEq (by
    rwa [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,Nat.card_coe_set_eq])
  let l (i : R) : D :=
    if h : i.val ∈ D then ⟨i.val,h⟩ else
      ⟨(e ⟨i.val,i.property,h⟩).val,(e ⟨i.val,i.property,h⟩).property.1⟩
  have fixed (i : R) (hi : i.val ∈ D) : (l i).val = i.val := by simp [l,hi]
  have moved (i : R) (hi : i.val ∉ D) : (l i).val ∉ R := by
    simp only [l,dite_eq_right hi]
    exact (e ⟨i.val,i.property,hi⟩).property.2
  have inj : Injective l := by
    intro i j eq
    have same : (l i).val = (l j).val := congrArg Subtype.val eq
    by_cases hi : i.val ∈ D
    · rw [fixed i hi] at same
      by_cases hj : j.val ∈ D
      · exact Subtype.ext (same.trans (fixed j hj))
      exact (moved j hj (same ▸ i.property)).elim
    by_cases hj : j.val ∈ D
    · rw [fixed j hj] at same
      exact (moved i hi (same.symm ▸ j.property)).elim
    simp only [l,dite_eq_right hi,dite_eq_right hj] at same
    exact Subtype.ext (congrArg (Subtype.val : ↥(R \ D) → J) (e.injective (Subtype.ext same)))
  refine ⟨Equiv.ofBijective l ((Fintype.bijective_iff_injective_and_card l).mpr
    ⟨inj,?_⟩),fixed,moved⟩
  rwa [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq]

theorem liftRank : LiftRank := by
  intro I J L _ _ _ f D d loss
  rw [← map_rows,← finrank_map_add_finrank_inf_ker (rows f D) d]
  exact Nat.add_le_add_left ((Submodule.finrank_mono inf_le_right).trans loss) _

/-- Transport the laminar family by the given bijection. Each new error
is the sum of a transported error and the change of its row. -/
theorem pullLaminar : PullLaminar := by
  rintro J L _ _ f g D R l k n ⟨h,tree,cost⟩ change
  let t := extend (Subtype.val : R → J) (fun i ↦ h (l i).val) 0
  have read (i : R) : t i.val = h (l i).val :=
    Subtype.val_injective.extend_apply _ _ i
  refine ⟨t,?_,?_⟩
  · intro i hi j hj
    rw [read ⟨i,hi⟩,read ⟨j,hj⟩]
    exact tree _ (l _).property _ (l _).property
  let H := rows (f - h) D
  let V := rows (fun i : R ↦ g i.val - f (l i).val) Set.univ
  have sub : rows (g - t) R ≤ H ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    let j : R := ⟨i,hi⟩
    have left : f (l j).val - h (l j).val ∈ H :=
      Submodule.subset_span ⟨_,(l j).property,rfl⟩
    have right : g i - f (l j).val ∈ V :=
      Submodule.subset_span ⟨j,Set.mem_univ _,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,left,_,right,?_⟩
    rw [Pi.sub_apply,read j]
    abel
  apply (Submodule.finrank_mono sub).trans
  exact (Nat.le_add_right _ _).trans
    ((Submodule.finrank_sup_add_finrank_inf_eq H V).le.trans (Nat.add_le_add cost change))

end GroupOptimization.GeneralDeltaIP.Interpolation
