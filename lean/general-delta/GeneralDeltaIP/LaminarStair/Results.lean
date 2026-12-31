import GeneralDeltaChallenges.LaminarStair
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.Binary.Duality

/-! # Recovering a triangular word from one position per triple -/

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Relations PairRepair Function Binary Module Matrix

namespace Stairs

variable {I : Type} [Fintype I] {n : ℕ} {q : Fin n → Bool → Bits I}
    {v : Fin n → Fin 3 → I} {x : Bits I}

theorem diagonal (inj : Injective (uncurry v)) (step : stair q v)
    (hx : x ∈ window q v) (i : Fin n) (prior : ∀ j < i, ∀ b, x (v j b) = 0)
    (a : Bool) : (∑ b, triple a b * x (v i b)) = 0 := by
  obtain ⟨orth, off⟩ := mem_cut.mp hx
  have row : q i a ∈ equations q := Submodule.subset_span ⟨(i,a), Set.mem_univ _, rfl⟩
  have eq : (∑ j : Fin n × Fin 3, q i a (uncurry v j) * x (uncurry v j)) =
      q i a ⬝ᵥ x := by
    refine Fintype.sum_of_injective (uncurry v) inj _ _ ?_ (fun _ ↦ rfl)
    intro l hl
    rw [off l hl, mul_zero]
  have zero := eq.trans (mem_dual.mp orth _ row)
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single i] at zero
  · simpa only [uncurry_apply_pair, step.1] using zero
  intro j ne
  apply Finset.sum_eq_zero
  intro b _
  change q i a (v j b) * x (v j b) = 0
  rcases ne.lt_or_gt with lt | lt
  · rw [prior j lt b, mul_zero]
  rw [step.2 i j lt a b, zero_mul]

theorem equal (inj : Injective (uncurry v)) (step : stair q v)
    (hx : x ∈ window q v) (i : Fin n) (prior : ∀ j < i, ∀ b, x (v j b) = 0)
    (b : Fin 3) : x (v i b) = x (v i 2) := by
  have left := diagonal inj step hx i prior false
  have right := diagonal inj step hx i prior true
  simp [Fin.sum_univ_three, triple] at left right
  have eq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  fin_cases b
  · exact eq _ _ left
  · exact eq _ _ right
  rfl

end Stairs

theorem stairThree : StairThree := by
  intro I _ n q v inj step
  let B (a : Fin 3) := Set.range (fun i ↦ v i a)
  refine ⟨B, ?_, fun a ↦ ⟨Set.subset_univ _, ?_⟩⟩
  · intro a b ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, same⟩
    exact ne (congrArg Prod.snd (inj (a₁ := (j,b)) (a₂ := (i,a)) same)).symm
  intro x hx pins
  have zero (i : Fin n) : ∀ b, x (v i b) = 0 := by
    induction i using WellFounded.induction (inferInstance : WellFoundedLT (Fin n)) with
    | h i ih =>
      intro b
      have same := Stairs.equal inj step hx i ih
      rw [same b, ← same a]
      exact pins _ ⟨i, rfl⟩
  funext l
  by_cases hit : l ∈ Set.range (uncurry v)
  · obtain ⟨⟨i,b⟩, rfl⟩ := hit
    exact zero i b
  exact (mem_cut.mp hx).2 l hit

theorem stairRank : StairRank := by
  intro I _ n q v inj
  have bound : finrank (ZMod 2) (equations q) ≤ n * 2 := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  have rank := finrank_add_finrank_dual (equations q)
  have total := Set.ncard_add_ncard_compl (Set.range (uncurry v))
  rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_fin, Nat.card_fin,
    Nat.card_eq_fintype_card] at total
  have cost : finrank (ZMod 2) (dual (equations q)) ≤ finrank (ZMod 2) (window q v) +
      (Set.range (uncurry v))ᶜ.ncard := sectionRank _ _
  have combined := (total.trans rank.symm).trans_le (Nat.add_le_add bound cost)
  omega

end GroupOptimization.GeneralDeltaIP.Laminar
