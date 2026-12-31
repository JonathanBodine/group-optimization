import GeneralDeltaChallenges.MarkRigid
import GeneralDeltaIP.MarkLink.Step
import GeneralDeltaIP.MarkTransfer.Assign

/-! # Rank preservation when donating labels to a shore

If the receiving shore already determines all the donated coordinates,
its rank stays fixed. Removing them one at a time would have to pass
through rank k on the losing shore before going below it. The lower
bound on cut order rules out even the first rank drop.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Rounding

open Binary Module Majorities

variable {ι : Type} [Fintype ι] {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {X T : Set ι} {k : ℕ}

theorem size (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) :
    rk B X ≤ Nat.card X := by
  classical
  simpa [rk, Nat.card_eq_fintype_card, finrank_pi] using (project B X).finrank_le

theorem donate (eq : cutOrder B X = k) (left : k < rk B X) (right : k < rk B Xᶜ)
    (lower : ∀ S : Set ι, k ≤ Nat.card S → k ≤ Nat.card ↥(Sᶜ : Set ι) → k ≤ cutOrder B S)
    (U : Set ι) (bound : rk B (Xᶜ ∪ U) ≤ rk B Xᶜ) : rk B (X \ U) = rk B X := by
  induction U, Set.toFinite U using Set.Finite.induction_on with
  | empty => simp
  | @insert a U _ _ ih =>
    have old := ih ((Linking.mono B (Set.union_subset_union_right Xᶜ
      (Set.subset_insert a U))).trans bound)
    let Y := X \ insert a U
    have loses : k ≤ rk B Y := by
      have sub : X \ U ⊆ insert a Y := by
        intro x hx
        by_cases h : x = a
        · exact .inl h
        exact .inr ⟨hx.1,fun mem ↦ hx.2 (mem.resolve_left h)⟩
      have le : rk B (X \ U) ≤ rk B Y + 1 :=
        (Linking.mono B sub).trans (Saturation.finrank_project_insert_le B Y a)
      omega
    have opp : rk B Yᶜ = rk B Xᶜ := by
      have h : Yᶜ = Xᶜ ∪ insert a U := by ext; simp [Y]; tauto
      rw [h]
      exact le_antisymm bound (Linking.mono B Set.subset_union_left)
    have ord := lower Y (loses.trans (size B _))
      ((right.le.trans_eq opp.symm).trans (size B _))
    have dim (S) : cutOrder B S + finrank (ZMod 2) B = rk B S + rk B Sᶜ :=
      cutOrder_add_finrank B S
    have := dim X
    have := dim Y
    change rk B Y = _
    exact le_antisymm (Linking.mono B Set.sdiff_subset) (by omega)

/-- Equal rank on a subset makes the vanishing kernels identical. -/
theorem knows_of_eq {Y : Set ι} (sub : Y ⊆ X) (eq : rk B Y = rk B X) :
    Knows B Y X := by
  let Z := fun S ↦ B ⊓ LinearMap.ker (restrictCoords (ZMod 2) S)
  have dim (S) : rk B S + finrank (ZMod 2) (Z S) = finrank (ZMod 2) B :=
    finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) S)
  have ker : Z X = Z Y := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro x ⟨hx,hz⟩
      exact ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦
        congrFun (LinearMap.mem_ker.mp hz) ⟨i,sub i.property⟩)⟩
    have := dim X
    have := dim Y
    omega
  intro x hx zero j hj
  have pin : x ∈ Z Y := ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ zero _ i.property)⟩
  rw [← ker] at pin
  exact congrFun (LinearMap.mem_ker.mp pin.2) ⟨j,hj⟩

theorem preserve (eq : cutOrder B X = k) (left : k < rk B X) (right : k < rk B Xᶜ)
    (lower : ∀ S : Set ι, k ≤ Nat.card S → k ≤ Nat.card ↥(Sᶜ : Set ι) → k ≤ cutOrder B S)
    (a : Knows B X T) (b : Knows B Xᶜ Tᶜ) :
    rk B T = rk B X ∧ (Nat.card X ≤ Nat.card T ∨ ∃ i, Witness B T i) := by
  have keep : Knows B Xᶜ (Xᶜ ∪ Tᶜ) := by
    rintro x hx zero i (h|h)
    · exact zero i h
    exact b x hx zero i h
  have same := donate eq left right lower Tᶜ keep.rank
  have sub : X \ Tᶜ ⊆ T := fun _ h ↦ not_not.mp h.2
  refine ⟨le_antisymm a.rank (same.symm.trans_le (Linking.mono B sub)),?_⟩
  by_cases h : X ⊆ T
  · left
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard h
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp h
  exact .inr ⟨i,out,fun x hx zero ↦ knows_of_eq Set.sdiff_subset same x hx
    (fun j hj ↦ zero _ (sub hj)) i hi⟩

end GroupOptimization.GeneralDeltaIP.Mark.Rounding
