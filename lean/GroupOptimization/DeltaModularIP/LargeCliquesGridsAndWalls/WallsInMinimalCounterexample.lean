import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.ReductionAndDuality
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.ExactRationalWalls
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.GridsInCounterexampleSequence
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.NoLargeCliquesInCounterexampleSequence
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.WallsFromGrids

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

/-- The image of the coordinate embedding gives the specified clique edge set.
Conversely, the bijection onto that set takes values outside the contracted set. -/
theorem Cliques.coordinateMinor_cliqueCut_iff {X : Type} (U : BinarySpace X) (p : ℕ) :
    CoordinateMinor U (BinaryReduction.cliqueCut p) ↔ ∃ Q, CliqueOn U Q p := by
  have cut : BinaryReduction.cliqueCut p = Clique.gradient p := by
    unfold BinaryReduction.cliqueCut Clique.gradient
    congr 1
    apply LinearMap.ext
    intro x
    funext i
    exact (CharTwo.sub_eq_add (x i.val.1) (x i.val.2)).symm
  rw [cut]
  constructor
  · rintro ⟨P, e, eq⟩
    let q := Subtype.val ∘ e
    have inj : Injective q := Subtype.val_injective.comp e.injective
    refine ⟨Set.range q, P, Set.disjoint_left.mpr ?_, Equiv.ofInjective q inj, ?_⟩
    · rintro _ hx ⟨i, rfl⟩
      exact (e i).property hx
    rw [sect, compl_compl, proj, ← Submodule.map_comp] at eq
    exact (gainBalancingAtLargeCliqueModel_aux_reading U P q).mp eq
  rintro ⟨Q, P, dis, e, he⟩
  let q : Clique.Edge p → ↥(Pᶜ) := fun i ↦ ⟨e i, Set.disjoint_right.mp dis (e i).property⟩
  have inj : Injective q := fun _ _ h ↦
    e.injective (Subtype.ext (congrArg (Subtype.val : ↥(Pᶜ) → X) h))
  refine ⟨P, ⟨q, inj⟩, ?_⟩
  rw [sect, compl_compl, proj, ← Submodule.map_comp]
  exact (gainBalancingAtLargeCliqueModel_aux_reading U P (Subtype.val ∘ e)).mpr he

/-- Proposition 7.17. Exclusion in both polarities is equivalent to ruling out
every possible edge set in the formulation of Theorem 7.11. -/
theorem BinaryReduction.excludesClique_iff {X : Type} [Fintype X] (V : BinarySpace X) (p : ℕ) :
    BinaryReduction.ExcludesClique V p ↔ ∀ Q, ¬ (CliqueOn V Q p ∨ CliqueOn (dual V) Q p) := by
  simp only [BinaryReduction.ExcludesClique, Cliques.coordinateMinor_cliqueCut_iff,
    not_exists, not_or, forall_and]

/-- Proposition 7.17 (Excluded clique minors and exact walls). Exclude a common
clique minor in both polarities. Pass to a subsequence and choose one polarity
for the entire sequence, obtaining exact oriented walls of diverging orders
with the same bounds as in Proposition 7.3(i)–(iii). -/
theorem wallsInMinimalCounterexample (D k : ℕ) (hD : 1 ≤ D) (s : ℕ → ℕ)
    {E : ℕ → Type} [∀ i, Fintype (E i)] (L : ∀ i, RationalSpace (E i))
    (hL : ∀ i, μ (L i) ≤ D) (hV : SequenceBounds (fun i ↦ bin (L i)) k s) :
    ∃ p : ℕ, 5 ≤ p ∧ (∀ i, BinaryReduction.ExcludesClique (bin (L i)) p) ∧
      ∃ (σ : ℕ → ℕ) (flip : Bool) (t : ℕ → ℕ), StrictMono σ ∧ Tendsto t atTop atTop ∧
        let M := fun i ↦ if flip then dual (L (σ i)) else L (σ i)
        SequenceBounds (fun i ↦ bin (M i)) k s ∧
        ∀ i, μ (M i) ≤ D ∧ BinaryReduction.ExcludesClique (bin (M i)) p ∧
          ∃ (H : Wall (E (σ i)) (t i)) (o : H.edges → Bool), proj (M i) H.edges = H.grad o := by
  obtain ⟨hs, hpos, hS⟩ := hV.2.2.2
  have hdual (i : ℕ) : bin (dual (L i)) = dual (bin (L i)) ∧ μ (dual (L i)) ≤ D := by
    obtain ⟨_, _, red, cap, _⟩ := reductionAndDuality (L i)
    exact ⟨red, cap.trans_le (hL i)⟩
  obtain ⟨b, hb⟩ := noLargeCliquesInCounterexampleSequence k s hs hpos
    (fun i ↦ bin (L i)) (fun i ↦ (hV.1 i).1) hV.2.1 hS
  let p := b + 5
  have hbp : b < p := by unfold p; omega
  have hex (i : ℕ) : BinaryReduction.ExcludesClique (bin (L i)) p :=
    (BinaryReduction.excludesClique_iff _ _).mpr fun Q h ↦ hbp.not_ge (hb i p Q h)
  refine ⟨p, by unfold p; omega, hex, ?_⟩
  let M (a : Bool) (i : ℕ) := if a then dual (L i) else L i
  have cap (a : Bool) (i : ℕ) : μ (M a i) ≤ D := by
    cases a
    · exact hL i
    · exact (hdual i).2
  let exactWall (a : Bool) (j i : ℕ) :=
    ∃ (H : Wall (E i) (j + 4)) (o : H.edges → Bool), proj (M a i) H.edges = H.grad o
  have late (j : ℕ) : ∀ᶠ i in atTop, exactWall false j i ∨ exactWall true j i := by
    let c := Nat.log 2 D
    let r := wallDescentOrder (max 0 c) (j + 4) c
    let m := gridWallThreshold k (r + 4)
    have rational := exactRationalWalls D 0 (j + 4) hD (by omega)
    have walls := wallsFromGrids k (r + 4) (by omega)
    filter_upwards [gridsInCounterexampleSequence (fun i ↦ bin (L i)) hV.2.2.1
      s hs hS (m + 1) (by omega)] with i grid
    obtain ⟨H, he⟩ := walls _ (bin (L i)) (m + 1) (hV.1 i).1 (Nat.succ_pos m) (Nat.le_succ m) grid
    have lift (a : Bool) (ha : proj (bin (M a i)) H.edges = H.cut) : exactWall a j i := by
      obtain ⟨H', _, o, ho⟩ := rational _ (M a i) _ H (cap a i) (Nat.le_add_right r 4)
        (by rw [ha, dist_eq, Binary.distance_self])
      exact ⟨H', o, ho⟩
    rcases he with he | he
    · exact .inl (lift false he)
    · apply Or.inr
      apply lift true
      change proj (bin (dual (L i))) _ = _
      rwa [(hdual i).1]
  obtain ⟨τ, hτ, both⟩ := extraction_forall_of_eventually late
  have one : ∃ a, ∃ᶠ j in atTop, exactWall a j (τ j) := by
    rcases frequently_or_distrib.mp (Eventually.of_forall (f := atTop) both).frequently with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨a, ha⟩ := one
  obtain ⟨ρ, hρ, hchosen⟩ := extraction_of_frequently_atTop ha
  let σ := τ ∘ ρ
  have hσ : StrictMono σ := hτ.comp hρ
  have small (i : ℕ) : SmallSides (dual (bin (L i))) s := by
    intro S
    rw [(basicProperties (bin (L i)) (bin (L i)) (bin (L i)) S).2.2.2.1.1]
    exact hS i S
  have seq : SequenceBounds (fun i ↦ bin (M a i)) k s := by
    cases a
    · exact ⟨hV.1, hV.2.1, hV.2.2.1, hs, hpos, hS⟩
    · have he : (fun i ↦ bin (M true i)) = (fun i ↦ dual (bin (L i))) :=
        funext fun i ↦ (hdual i).1
      rw [he]
      refine ⟨?_, ?_, hV.2.2.1, hs, hpos, small⟩
      · intro i
        simp only [dual_eq, Binary.dual_dual]
        exact ⟨(hV.1 i).2, (hV.1 i).1⟩
      · simpa only [dreg_eq, dual_eq, Binary.regularDistance_dual] using hV.2.1
  have excl (i : ℕ) : BinaryReduction.ExcludesClique (bin (M a i)) p := by
    cases a
    · exact hex i
    · change BinaryReduction.ExcludesClique (bin (dual (L i))) p
      rw [(hdual i).1]
      refine ⟨(hex i).2, ?_⟩
      simp only [dual_eq, Binary.dual_dual]
      exact (hex i).1
  refine ⟨σ, a, fun j ↦ ρ j + 4, hσ, tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ _)
    hρ.tendsto_atTop, ?_⟩
  exact ⟨⟨fun i ↦ seq.1 (σ i), seq.2.1.comp hσ.tendsto_atTop,
    seq.2.2.1.comp hσ.tendsto_atTop, hs, hpos, fun i ↦ seq.2.2.2.2.2 (σ i)⟩,
    fun i ↦ ⟨cap a (σ i), excl (σ i), hchosen i⟩⟩

end GroupOptimization.DeltaModularIP
end
