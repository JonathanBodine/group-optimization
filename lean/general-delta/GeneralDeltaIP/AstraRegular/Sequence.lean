import GeneralDeltaChallenges.AstraRegularSequence
import GeneralDeltaIP.AstraRegular.Wall
import GeneralDeltaIP.Paper3.KpConclusion
import GeneralDeltaIP.Paper3.Concentration
import GeneralDeltaIP.Paper3.SubwallLinear
import GeneralDeltaIP.Minimum.Family

/-! # Uniform shore and clique bounds along sequences -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Function Saturation Cap Minimum
open GroupOptimization.GeneralDeltaIP.Flag Paper.S3
open scoped Classical

variable {E : ℕ → Type} [∀ n, Fintype (E n)] {L : ∀ n, Submodule ℚ (E n → ℚ)}
  {D k p : ℕ} {s : ℕ → ℕ}

theorem Family.dualFamily (h : Family D k s L) : Family D k s (fun n ↦ dual (L n)) := by
  refine ⟨h.1, by simpa using h.2.1, fun n ↦ ?_⟩
  obtain ⟨cap, len, co, control⟩ := h.2.2 n
  simp only [rho_dual, modTwo_dual, dual_dual]
  exact ⟨cap, co, len, control.dual⟩

theorem minimalSequence : MinimalSequence := by
  intro D small E _ L minimal
  have hd : 2 ≤ D := by
    by_contra! low
    have z := (regular_modTwo_of_atMost_one (rho_le_iff.mp
      ((minimal 0).1.trans (show D ≤ 1 by omega)))).zero
    have := (minimal 0).2.1.trans (regularCost_le_twice_regularDistance _)
    omega
  obtain ⟨g, mono, pos, bound⟩ := concentration D hd small
  choose N good using bound
  let s := fun w ↦ g w + ∑ j ∈ Finset.range (w+1), Fintype.card (E (N j))
  have ms : Monotone s := by
    intro w v h
    exact Nat.add_le_add (mono h) (Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.succ_le_succ h)))
  have growth (n : ℕ) : n + 1 ≤ 2 * regularDistance (modTwo (L n)) :=
    (minimal n).2.1.trans (regularCost_le_twice_regularDistance _)
  have family : Family D (2 * Nat.log 2 D) s L := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      refine ⟨2*a, fun n hn ↦ ?_⟩
      have := (regularDistance_le_finrank (modTwo (L n))).trans
        (Nat.le.intro (finrank_add_finrank_dual (modTwo (L n))))
      change a ≤ Nat.card (E n)
      rw [Nat.card_eq_fintype_card]
      have := growth n
      omega
    · intro a
      refine ⟨2*a, fun n hn ↦ ?_⟩
      change a ≤ regularDistance (modTwo (L n))
      have := growth n
      omega
    intro n
    have cap := (minimal n).1
    obtain ⟨len, val, _⟩ := valuationBounds (L n)
    have h := len.trans (val.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right cap)))
    refine ⟨cap, h, by rwa [Flag.dual_eq], ?_⟩
    intro X
    let w := cutOrder (modTwo (L n)) X
    by_cases late : N w ≤ n + 1
    · have cond := good w (n+1) late _ (minimal n) X (min_le_right _ _)
      apply le_trans (b := g w) _ (Nat.le_add_right _ _)
      rcases cond.2 with left | right
      · exact (min_le_left _ _).trans left.1
      · exact (min_le_right _ _).trans right.1
    have card : Nat.card X ≤ Nat.card (E n) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α := E n)] at card
    have m := (minimal n).card_le (minimal (N w)) (by omega)
    have inc : Fintype.card (E (N w)) ≤ s w :=
      (Finset.single_le_sum (f := fun j ↦ Fintype.card (E (N j))) (fun _ _ ↦ Nat.zero_le _)
        (show w ∈ Finset.range (w+1) by simp)).trans (Nat.le_add_left _ _)
    exact (min_le_left _ _).trans (card.trans (m.trans inc))
  exact ⟨hd, fun n ↦ modTwo_dual _, s, ms, fun j ↦ (pos j).trans_le (Nat.le_add_right _ _),
    family, family.dualFamily⟩

theorem largeCliques : LargeCliques := fun k ↦ (uniformClique k).1

private theorem impossible {I : Type} [Fintype I] (U : Space I) (m : ℕ)
    (size : Fintype.card I + 1 < m) : ¬ HasMinor U (Clique.gradient m) := by
  intro h
  obtain ⟨_, f, inj, _⟩ := (Grid.readMinor _ _).mp h
  let q : Fin (Fintype.card I + 1) → Clique.Edge m := fun i ↦
    ⟨(⟨0, by omega⟩, ⟨i.val+1, by omega⟩), by simp⟩
  have iq : Injective q := by
    intro i j eq
    exact Fin.ext (Nat.succ.inj (congrArg (fun e : Clique.Edge m ↦ e.val.2.val) eq))
  have := Fintype.card_le_of_injective _ (inj.comp iq)
  simp at this

theorem noClique : NoClique := by
  intro k s mono E _ U len control grows
  obtain ⟨a, N, bound⟩ := (uniformClique k).2 s mono
  obtain ⟨j, late⟩ := grows (a+1)
  let u := ∑ n ∈ Finset.range j, Fintype.card (E n)
  refine ⟨5+N+u, by omega, ?_⟩
  intro n m hm
  by_cases hn : j ≤ n
  · exact bound _ (len n) (control n) (late n hn) m (by omega)
  have small : Fintype.card (E n) ≤ u := Finset.single_le_sum
    (f := fun i ↦ Fintype.card (E i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  exact ⟨impossible _ _ (by omega), impossible _ _ (by omega)⟩

private theorem Grows.comp {u : ℕ → ℕ} (g : Grows u) {f : ℕ → ℕ} (hf : StrictMono f) :
    Grows (fun n ↦ u (f n)) := by
  intro a
  obtain ⟨N, b⟩ := g a
  exact ⟨N, fun n late ↦ b _ (late.trans (hf.id_le n))⟩

private theorem retain (h : Family D k s L) (no : Excludes (fun n ↦ modTwo (L n)) p)
    (g : GrowingWalls (fun n ↦ modTwo (L n))) : Retained D k s p L := by
  obtain ⟨C, pos, sub⟩ := Subwall.linearOrder D 0
  obtain ⟨f, mono, wall⟩ := g
  let u := fun n ↦ f (C*(n+4))
  have hu : StrictMono u := mono.comp (show StrictMono (fun n ↦ C*(n+4)) from
    fun _ _ lt ↦ Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right lt _) pos)
  refine ⟨u, hu, ⟨h.1.comp hu, h.2.1.comp hu, fun n ↦ h.2.2 _⟩,
    fun n ↦ no _, ?_⟩
  intro n
  obtain ⟨r, large, d, e, inj, read⟩ := wall (C*(n+4))
  obtain ⟨M, signs, eq⟩ := (sub r (n+4) (by omega) large).1 d (L (u n)) e
    (h.2.2 _).1 inj (by
      rw [Subwall.graph_tension]
      change distance (Replication.copies (modTwo (L (f (C*(n+4))))) e)
        (Subdivision.paths (ZMod 2) (Wall.lo r) (Wall.hi r) d) ≤ 0
      rw [read, distance_self])
  exact ⟨n+4, le_rfl, M.d, signs, e ∘ M.steps, inj.comp M.edges,
    by rwa [← Replication.copies_comp]⟩

theorem wallSequence : WallSequence := by
  intro D k s mono E _ L h
  have len := fun n ↦ (h.2.2 n).2.1
  have control := fun n ↦ (h.2.2 n).2.2.2
  obtain ⟨p, large, no⟩ := noClique k s mono (fun n ↦ modTwo (L n)) len control h.2.1
  refine ⟨p, large, no, ?_⟩
  have grids : ∀ r N : ℕ, ∃ n ≥ N, HasMinor (modTwo (L n)) (Grid.gradient r) := by
    intro r N
    obtain ⟨b, grid⟩ := gridGrowth s mono r
    obtain ⟨i, late⟩ := h.1 b
    exact ⟨max N i, le_max_left _ _, grid _ (late _ (le_max_right _ _)) (control _)⟩
  rcases commonPolarity _ k p len (fun n ↦ (no n p le_rfl).2) grids with wall | wall
  · exact .inl (retain h no wall)
  right
  apply retain h.dualFamily
  · intro n m le
    simpa using (no n m le).symm
  · simpa using wall

end GroupOptimization.GeneralDeltaIP.Astra.Regular
