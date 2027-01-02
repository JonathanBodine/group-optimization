import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.BasicProperties
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.ReductionTheorem
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.LargeCliquesForceGraphicFrame

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Terminal

variable {E Θ : Type} [Fintype E] [Fintype Θ]

private theorem noLargeCliquesInCounterexampleSequence_aux_edges {n : ℕ}
    {V : BinarySpace E} {Q : Set E} (hc : CliqueOn V Q n) : n ≤ Nat.card Q + 1 := by
  obtain ⟨_, _, e, _⟩ := hc
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    let f (i : Fin n) : CliqueEdge (n + 1) := ⟨(i.castSucc, Fin.last _), i.isLt⟩
    have inj : Injective f := fun _ _ eq ↦ Fin.ext (congrArg (fun x ↦ x.val.1.val) eq)
    have h := Nat.card_le_card_of_injective (e ∘ f) (e.injective.comp inj)
    rw [Nat.card_fin] at h
    exact Nat.succ_le_succ h

end

/-- Theorem 7.11 (No large cliques in a counterexample sequence). Bounded
layers and small shores with diverging distance to regularity give a uniform
upper bound on clique minor orders in both polarities. -/
theorem noLargeCliquesInCounterexampleSequence (k : ℕ) (s : ℕ → ℕ)
    (hs : Monotone s) (hpos : ∀ q, 0 < s q) {E : ℕ → Type} [∀ i, Fintype (E i)]
    (V : ∀ i, BinarySpace (E i)) (hl : ∀ i, layers (V i) ≤ k)
    (hd : Tendsto (fun i ↦ dreg (V i)) atTop atTop) (hS : ∀ i, SmallSides (V i) s) :
    ∃ b : ℕ, ∀ i n Q, CliqueOn (V i) Q n ∨ CliqueOn (dual (V i)) Q n → n ≤ b := by
  let b := frameDistanceBound k
  let c := Nat.choose (2 * b + 3) 2
  obtain ⟨n₀, frame⟩ := largeCliquesForceGraphicFrame k
  let w := 2 + 2 * b
  let a := max b (s w)
  obtain ⟨B, reduction⟩ := reductionTheorem k a
  have late {X : Type} [Fintype X] (U : BinarySpace X) (hu : layers U ≤ k)
      (hbig : B < dreg U) (small : SmallSides U s) {Q n} (hc : CliqueOn U Q n) :
      n ≤ n₀ + c + s w + 1 := by
    by_contra! high
    have hq : c + s w < Nat.card Q := by
      have := noLargeCliquesInCounterexampleSequence_aux_edges hc
      omega
    obtain ⟨Y, Θ, inst, F, rep, close, few⟩ := frame _ U Q n hu hc (by omega)
    have ctl : Minimum.Controlled U s := by
      intro S
      simpa only [Nat.card_coe_set_eq, conn_eq] using small S
    apply hbig.not_ge
    apply (reduction U hu).1
    refine .inr (.inr (.inl ⟨Y, Θ, F.C, inst, inferInstance, F.F, rep, F.small,
      close.trans (le_max_left _ _), ?_⟩))
    intro j
    let S := F.F.cell ⁻¹' {j}
    have order : Binary.cutOrder U S ≤ w :=
      Pair.cutOrder_le_of_dual_distance close S
        (noLargeCliquesInCounterexampleSequence_aux_order Y F rep j)
    have marks : Nat.card ↥(Q ∩ S) ≤ c := by
      rw [Nat.card_coe_set_eq]
      exact few j
    have size := Pair.controlled_cell_size ctl hs order marks hq
    apply Or.inl
    apply (Binary.regularDistance_le_finrank _).trans
    apply le_trans _ (size.trans (le_max_right b (s w)))
    simpa only [finrank_pi, Nat.card_eq_fintype_card] using (Submodule.finrank_le (proj Y S))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.eventually (eventually_ge_atTop (B + 1)))
  let m := (Finset.range N).sup fun i ↦ Nat.card (E i)
  refine ⟨max (m + 1) (n₀ + c + s w + 1), ?_⟩
  intro i n Q h
  by_cases hi : i < N
  · have qle : Nat.card Q ≤ Nat.card (E i) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have le : Nat.card (E i) ≤ m := Finset.le_sup (f := fun i ↦ Nat.card (E i))
      (Finset.mem_range.mpr hi)
    apply le_trans _ (le_max_left _ _)
    have hq : n ≤ Nat.card Q + 1 := h.elim noLargeCliquesInCounterexampleSequence_aux_edges
      noLargeCliquesInCounterexampleSequence_aux_edges
    omega
  have big : B < dreg (V i) := hN i (le_of_not_gt hi)
  apply le_trans _ (le_max_right _ _)
  rcases h with h | h
  · exact late _ (hl i) big (hS i) h
  · have properties := basicProperties (V i) (V i) (V i) ∅
    have dl := properties.2.2.2.2.1
    have dd := properties.2.2.1.1
    refine late _ (dl.trans_le (hl i)) (big.trans_eq dd.symm) ?_ h
    intro S
    rw [(basicProperties (V i) (V i) (V i) S).2.2.2.1.1]
    exact hS i S

end GroupOptimization.DeltaModularIP
end
