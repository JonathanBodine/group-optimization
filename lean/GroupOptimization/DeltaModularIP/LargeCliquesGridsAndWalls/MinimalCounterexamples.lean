import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.BasicProperties
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.SharpLayerBound
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.BoundedReplacementOfShore
import GroupOptimization.DeltaModularIP.Shared.Minimum.Family

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

private theorem minimalCounterexamples_aux_size {E : Type} [Fintype E] {D b M : ℕ}
    {L : RationalSpace E} (S : Set E)
    (hr : ∀ T : Set E, conn L T = conn (bin L) T → conn (bin L) T ≤ b →
      Regular (sect (bin L) T) → Regular (proj (bin L) T) → T.ncard ≤ M)
    (hb : conn (bin L) S ≤ b) (hc : Minimum.Cut D L S) :
    min S.ncard Sᶜ.ncard ≤ M := by
  obtain ⟨he, _, _, _, _, h⟩ := hc
  rw [conn_eq, bin_eq] at hb
  rcases h with ⟨_, _, _, _, hp, hs⟩ | ⟨_, _, _, _, hp, hs⟩
  · apply (min_le_right _ _).trans
    apply hr Sᶜ _ _ hs hp
    · rw [conn_eq, conn_eq, bin_eq, Binary.cutOrder_compl, Binary.cutOrder_compl, he]
    · rwa [conn_eq, bin_eq, Binary.cutOrder_compl]
  · exact (min_le_left _ _).trans (hr S (by rw [conn_eq, conn_eq, bin_eq, he])
      (by rwa [conn_eq, bin_eq]) hs hp)

private theorem minimalCounterexamples_aux_shores {D : ℕ} (hD : 2 ≤ D)
    (hleast : IsLeast {a | Unbounded (@sdreg) a} D)
    {E : ℕ → Type} [∀ i, Fintype (E i)] (L : ∀ i, RationalSpace (E i))
    (hL : ∀ i, Minimal D (i + 1) (L i)) (b : ℕ) :
    ∃ M, ∀ i (S : Set (E i)), conn (bin (L i)) S ≤ b → min S.ncard Sᶜ.ncard ≤ M := by
  have hprev : ¬ Unbounded (@sdreg) (D - 1) := fun h ↦
    (show D - 1 < D by omega).not_ge (hleast.2 h)
  unfold Unbounded at hprev
  push Not at hprev
  obtain ⟨A, ha⟩ := hprev
  have hA : ∀ {X : Type} [Fintype X] (M : RationalSpace X), Cap.rho M < D → d₂ M ≤ A := by
    intro X inst M h
    apply (Binary.regularDistance_le_regularCost _).trans
    exact (ha X inst M (by rw [μ_eq_rho]; omega)).le
  obtain ⟨M, repl⟩ := boundedReplacementOfShore D b (by omega)
  let N := 2 * (2 * A + b + 2 * Nat.log 2 D)
  refine ⟨max M (Nat.card (E N)), ?_⟩
  intro i S hb
  by_cases hi : i + 1 ≤ N
  · apply (min_le_left _ _).trans
    exact (Set.ncard_le_card S).trans (((hL i).2.2 _ (L N) (hL N).1
      (hi.trans ((Nat.le_succ N).trans (hL N).2.1))).trans (le_max_right _ _))
  have hm : Minimum.Minimal D (i + 1) (L i) := by
    refine ⟨(hL i).1, (hL i).2.1, ?_⟩
    intro X inst W hW ht
    simpa only [Nat.card_eq_fintype_card] using (hL i).2.2 X W hW ht
  have hc := (hm.low_cuts hD hA (w := b) (lt_of_not_ge hi)).2 S
    (by rwa [conn_eq] at hb)
  apply le_trans _ (le_max_left _ _)
  apply minimalCounterexamples_aux_size (L := L i) S _ hb hc
  intro T he ht hs hp
  obtain ⟨X, inst, W, hsize, hμ, hcost, _⟩ := repl _ (L i) T (hL i).1 he ht hs hp
  have hcard := (hL i).2.2 _ W (hμ.trans_le (hL i).1) ((hL i).2.1.trans_eq hcost.symm)
  rw [Nat.card_sum, Nat.card_coe_set_eq] at hcard
  have := Set.ncard_add_ncard_compl T
  omega

/-- Proposition 7.3 (Minimal counterexamples). At the least D for unbounded
symmetric distance, take smallest examples at thresholds i + 1. Then D ≥ 2.
Both polarities have the same layer and small-shore bounds, diverging distance
and size, and the stated reductions and maximal-minor bounds. -/
theorem minimalCounterexamples (D₀ : ℕ) (h₀ : Unbounded (@dreg) D₀) :
    (∃ D : ℕ, IsLeast {a | Unbounded (@sdreg) a} D ∧
      ∃ (E : ℕ → Type) (_ : ∀ i, Fintype (E i)) (L : ∀ i, RationalSpace (E i)),
        ∀ i, Minimal D (i + 1) (L i)) ∧
    ∀ D : ℕ, IsLeast {a | Unbounded (@sdreg) a} D →
      ∀ {E : ℕ → Type} [∀ i, Fintype (E i)] (L : ∀ i, RationalSpace (E i)),
        (∀ i, Minimal D (i + 1) (L i)) →
        let V := fun i ↦ bin (L i)
        let k := 2 * Nat.log 2 D
        2 ≤ D ∧ ∃ s : ℕ → ℕ, SequenceBounds V k s ∧
          SequenceBounds (fun i ↦ dual (V i)) k s ∧
          ∀ i, bin (dual (L i)) = dual (V i) ∧ μ (dual (L i)) ≤ D := by
  constructor
  · have hex : ∃ D : ℕ, Unbounded (@sdreg) D := by
      refine ⟨D₀, fun n ↦ ?_⟩
      obtain ⟨X, inst, M, hM, hn⟩ := h₀ n
      exact ⟨X, inst, M, hM, hn.trans (Binary.regularDistance_le_regularCost _)⟩
    let D := Nat.find hex
    have hD : Unbounded (@sdreg) D := Nat.find_spec hex
    refine ⟨D, ⟨hD, fun _ ha ↦ Nat.find_min' hex ha⟩, ?_⟩
    have hmin (i : ℕ) : ∃ (X : Type) (_ : Fintype X) (M : RationalSpace X),
        Minimal D (i + 1) M := by
      obtain ⟨X, inst, M, hM, hi⟩ := hD (i + 1)
      obtain ⟨Y, instY, N, hN⟩ := Minimum.exists_minimal_of_witness (L := M) hM hi
      refine ⟨Y, instY, N, hN.1, hN.2.1, ?_⟩
      intro Z instZ P hP ht
      simpa only [Nat.card_eq_fintype_card] using hN.2.2 P hP ht
    choose E inst L hL using hmin
    exact ⟨E, inst, L, hL⟩
  intro D hD E inst L hL
  dsimp only
  have htwo : 2 ≤ D := by
    by_contra! h
    have hr := Saturation.regular_modTwo_of_atMost_one
      (μ_le_iff.mp ((hL 0).1.trans (show D ≤ 1 by omega)))
    have bad := (hL 0).2.1.trans ((Binary.regularCost_le _ hr).trans_eq (Binary.codimSum_self _))
    omega
  choose m hm using minimalCounterexamples_aux_shores htwo hD L hL
  let s := fun b ↦ (Finset.range (b + 1)).sup m + 1
  have hmono : Monotone s := fun _ _ h ↦
    Nat.succ_le_succ (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h)))
  have hpos : ∀ q, 0 < s q := fun _ ↦ Nat.succ_pos _
  have hS (i : ℕ) : SmallSides (bin (L i)) s := by
    intro S
    exact (hm _ i S le_rfl).trans ((Finset.le_sup (f := m)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans (Nat.le_succ _))
  have hl (i : ℕ) := (sharpLayerBound (L i)).1
  have bound (i : ℕ) : layers (bin (L i)) ≤ 2 * Nat.log 2 D :=
    (hl i).1.trans ((hl i).2.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right (hL i).1)))
  have hd : Tendsto (fun i ↦ dreg (bin (L i))) atTop atTop := by
    refine tendsto_atTop.2 fun a ↦ ?_
    filter_upwards [eventually_ge_atTop (2 * a)] with i hi
    have : i + 1 ≤ 2 * dreg (bin (L i)) :=
      (hL i).2.1.trans (Binary.regularCost_le_twice_regularDistance _)
    omega
  have hsize : Tendsto (fun i ↦ Nat.card (E i)) atTop atTop := by
    apply tendsto_atTop_mono _ hd
    intro i
    apply (Binary.regularDistance_le_finrank _).trans
    simpa only [finrank_pi, Nat.card_eq_fintype_card] using
      (Submodule.finrank_le (bin (L i)))
  have hd' (i : ℕ) : layers (dual (bin (L i))) = layers (bin (L i)) :=
    (basicProperties (bin (L i)) (bin (L i)) (bin (L i)) ∅).2.2.2.2.1
  refine ⟨htwo, s, ⟨fun i ↦ ⟨bound i, (hd' i).trans_le (bound i)⟩, hd, hsize,
    hmono, hpos, hS⟩, ⟨?_, ?_, hsize, hmono, hpos, ?_⟩, ?_⟩
  · intro i
    simp only [dual_eq, Binary.dual_dual]
    exact ⟨(hd' i).trans_le (bound i), bound i⟩
  · simpa only [dreg_eq, dual_eq, Binary.regularDistance_dual] using
      (show Tendsto (fun i ↦ dreg (bin (L i))) atTop atTop from hd)
  · intro i S
    dsimp only
    rw [(basicProperties (bin (L i)) (bin (L i)) (bin (L i)) S).2.2.2.1.1]
    exact hS i S
  · intro i
    obtain ⟨_, _, red, cap, _⟩ := reductionAndDuality (L i)
    exact ⟨red, cap.trans_le (hL i).1⟩

end GroupOptimization.DeltaModularIP
end
