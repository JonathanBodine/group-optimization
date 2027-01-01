import GeneralDeltaIP.Paper3.Compression
import GeneralDeltaIP.DeviceLimits.Results

/-!
# Stability under two edits and compressions

We formulate the sequence conclusions as uniform finite estimates.
To bound the input distance from a bound on the output distance, it
suffices that the width outside every nonsingleton device exceed the
current shore bound at order two.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Device Module GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {U : Space E} {V : Space M} {h n : ℕ}

theorem idleStep : IdleStep := by
  intro E inst U h n
  refine ⟨E, inst, id, U, U, .inl rfl, by rw [distance_self]; exact Nat.zero_le _,
    ?_, fun _ ↦ .inl (by simp)⟩
  refine ⟨E, inst, id, Ordinary.graph E, id, LinearMap.proj, Ordinary.inputs,
    Ordinary.catalog, fun z _ ↦ ⟨z, rfl⟩, ?_⟩
  apply le_antisymm
  · exact fun z hz ↦ ⟨Sum.elim z z, ⟨Ordinary.mem.mpr rfl, hz⟩, rfl⟩
  rintro _ ⟨v, ⟨hv, hu⟩, rfl⟩
  rw [Ordinary.mem.mp hv]
  exact hu

theorem WideStep.step (hs : WideStep U V h n) : Step U V h := by
  obtain ⟨_, _, _, W, Z, pol, edit, comp, _⟩ := hs
  exact singleStep U W Z V h pol edit comp.raw

omit [Fintype M] in
theorem WideStep.lower (hs : WideStep U V h n) {m : ℕ} (hm : m ≤ n) :
    WideStep U V h m := by
  obtain ⟨C, inst, t, W, Z, pol, edit, comp, outside⟩ := hs
  exact ⟨C, inst, t, W, Z, pol, edit, comp, fun c ↦
    (outside c).imp_right (fun he ↦ hm.trans_lt he)⟩

theorem tight_bounds (u : Space E) (a : ℕ) (h : Tight u a) :
    regularDistance u ≤ a ∧ branchWidth u ≤ a := by
  rcases h with low | high
  · exact ⟨(regularDistance_le_finrank u).trans low, (branchWidth_le_rank u).trans low⟩
  have le : Fintype.card E - finrank (ZMod 2) u ≤ a := by omega
  refine ⟨(regularDistance_le_corank u).trans le, ?_⟩
  rw [← branchWidth_dual u]
  exact (branchWidth_le_rank _).trans (by rw [finrank_dual]; exact le)

theorem tight_cuts {g : ℕ → ℕ} (h : Minimum.Controlled U g) : OnCuts (@Tight) U g := by
  intro S
  rcases min_le_iff.mp (h S) with ha | hb
  · rw [Nat.card_eq_fintype_card] at ha
    exact .inl (.inr (ha.trans (Nat.le_add_left _ _)))
  rw [Nat.card_eq_fintype_card] at hb
  exact .inr (.inr (hb.trans (Nat.le_add_left _ _)))

theorem restore_step (k a h : ℕ) (g : ℕ → ℕ) (hg : Monotone g) :
    ∃ b : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      nonregularity U ≤ k → OnCuts (@Tight) U g → WideStep U V h b →
      regularDistance V ≤ a → regularDistance U ≤ b := by
  let w := moved g h 2
  obtain ⟨b, hb⟩ := restore (k + 2*h) a (w+1)
  refine ⟨w + (h+b), ?_⟩
  rintro E M _ _ U V count cuts ⟨C, _, t, W, Z, pol, edit, comp, outside⟩ cost
  obtain ⟨t', s', Y, f, ht, fr, real, rfl⟩ := comp.frame
  have tight := rankEdit U W Z g h hg cuts pol edit
  have localBound (i) : regularDistance (project Z (t' ⁻¹' {i})) ≤ w+1 := by
    let S := t' ⁻¹' {i}
    let T := t ⁻¹' {i.1}
    have sub : S ⊆ T := by
      intro j hj
      exact (ht j).symm.trans (congrArg Prod.fst (show t' j = i from hj))
    rcases outside i.1 with small | big
    · have hc := (Set.ncard_le_ncard sub).trans small
      have hd : regularDistance (project Z S) ≤ Fintype.card S :=
        (regularDistance_le_corank _).trans (Nat.sub_le _ _)
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hd
      exact hd.trans (hc.trans (Nat.le_add_left _ _))
    have hw : moved g h (cutOrder Z S) ≤ w := moved_mono hg h (deviceCut _ _ _ _ fr Z real i)
    rcases tight S with hs | hs
    · exact (tight_bounds _ _ hs).1.trans (hw.trans (Nat.le_succ w))
    have hlow := (projection_bounds Z (Set.compl_subset_compl.mpr sub)).2.trans
      ((tight_bounds _ _ hs).2.trans hw)
    exact False.elim (big.not_ge (hlow.trans (Nat.le_add_right _ _)))
  have hc := hb _ _ _ _ fr Z real (pol.flags edit count) cost localBound
  exact (pol.restore edit hc).trans (Nat.le_add_left _ _)

theorem stableSteps : StableSteps := by
  intro k h g hg
  let G := fun w ↦ 6 * budget (budget g h) h w + 9
  refine ⟨k + 2*h + 2*h, G, ?_, ?_⟩
  · intro i j hij
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (budget_mono (budget_mono hg h) h hij)) _
  intro a
  obtain ⟨b, hb⟩ := restore_step (k + 2*h) a h (budget g h) (budget_mono hg h)
  obtain ⟨d, hd⟩ := restore_step k b h g hg
  refine ⟨max b d, ?_⟩
  intro E M I _ _ _ U V W count cuts far one two
  obtain ⟨hv, cv⟩ := first k h g hg U V count cuts one.step
  have hw := (second _ h _ (budget_mono hg h) V W hv cv two.step).1
  refine ⟨hw, ?_, secondWidth h g hg U V W cuts one.step two.step⟩
  by_contra! near
  have cost := hb V W hv cv (two.lower (le_max_left _ _)) near
  exact far.not_ge ((hd U V count (tight_cuts cuts) (one.lower (le_max_right _ _)) cost).trans
    (le_max_right _ _))

theorem excludeJoins : ExcludeJoins := by
  refine ⟨idleStep, ?_⟩
  intro k h g hg
  obtain ⟨a,b,bound⟩ := twoCompressions k h g hg
  exact ⟨a,b,fun U V W count cuts far one two join ↦
    far.not_ge (bound U V W count cuts one.step two.step join)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
