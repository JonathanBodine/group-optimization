import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SelectedBadBlocksUniform

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Stage one, Step 1 after (B.8). The same m from Lemma B.13 bounds every family
of bad order-two blocks satisfying (B.8), including the one chosen by `minorityFamily`.
For any m + 1 members, `Designation.orient` from Claim B.K supplies a small shore
on each whole-block cut of order at most b. Higher orders already exceed 2(m + 1). -/
theorem minorityFamilyBound (k a : ℕ) :
    ∃ m : ℕ, ∀ {E C : Type} [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
      (J : Set E), layers V ≤ k → InternalBound (sect V Jᶜ) a →
      (∀ M, Selection V p J M → M.card ≤ m) ∧
      (let b := 4 * m + 2
       (∀ X, Whole p X → conn V X ≤ b → Small V X ∨ Small V Xᶜ) →
       (∀ c, conn V (block p c) ≤ 2) → PrivateBases V p J →
       (∀ c, conn V (block p c) = 2 → Representatives (cleared V J) (block p c) Set.univ) →
       ∀ 𝓕 : Finset C, (∀ c ∈ 𝓕, conn V (block p c) = 2 ∧ ¬ GoodTwo V (block p c)) →
         Minority V p b 𝓕 → 𝓕.card ≤ m) := by
  obtain ⟨n₀, _, bound⟩ := selectedBadBlocksUniform k a
  let ℓ := max 6 n₀
  let m := 2 * (8 * a + 1) * (ℓ + 8 * a)
  refine ⟨m, ?_⟩
  intro E C _ _ V p J hk center
  have limit (M) (sel : Selection V p J M) : M.card ≤ m :=
    (bound ℓ le_rfl V p J M hk center sel).le
  refine ⟨limit, ?_⟩
  intro b orient order bases directions 𝓕 bad minority
  by_contra! large
  obtain ⟨M, sub, size⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ 𝓕.card from large)
  have count (X) : blockCount p M X ≤ blockCount p 𝓕 X :=
    Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have cuts (X) (whole : Whole p X) :
      2 * min (blockCount p M X) (blockCount p M Xᶜ) ≤ conn V X := by
    by_cases low : conn V X ≤ b
    · rcases orient X whole low with small | small
      · exact (Nat.mul_le_mul_left 2 ((min_le_left _ _).trans (count X))).trans
          (minority X whole low small)
      have whole' : Whole p Xᶜ := fun _ _ eq hi hj ↦ hi (whole eq.symm hj)
      have same : conn V Xᶜ = conn V X := by rw [conn_eq, conn_eq, Binary.cutOrder_compl]
      exact (Nat.mul_le_mul_left 2 ((min_le_right _ _).trans (count Xᶜ))).trans
        ((minority Xᶜ whole' (same.trans_le low) small).trans_eq same)
    have le : blockCount p M X ≤ M.card := Finset.card_le_card (Finset.filter_subset _ _)
    change ¬ conn V X ≤ 4 * m + 2 at low
    omega
  have := limit M ⟨order, bases, directions, fun c hc ↦ bad c (sub hc), cuts⟩
  omega

end GroupOptimization.DeltaModularIP.Reduction
end
