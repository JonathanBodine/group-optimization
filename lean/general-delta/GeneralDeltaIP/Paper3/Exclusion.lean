import GeneralDeltaIP.Paper3.Steps
import GeneralDeltaIP.DeviceCliqueLimit.Results

/-! # Clique exclusion through two compressions (Proposition 3.7(3)) -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Device DeviceClique Clique

theorem smaller_clique {E : Type} {U : Space E} {p q : ℕ}
    (hp : p ≤ q) (h : HasMinor U (gradient q)) : HasMinor U (gradient p) := by
  obtain ⟨P, l, inj, off, eq⟩ := (Grid.readMinor U _).mp h
  have spec : Specified U l P :=
    ⟨inj, Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩; exact off i), eq⟩
  exact Survivor.minor (spec.thin (Fin.castLEOrderEmb hp))

theorem excluded_step (p h : ℕ) (hp : 3 ≤ p) :
    ∃ q, 3 ≤ q ∧ ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      Lacks p U → WideStep U V h 0 → Lacks q V := by
  have large : 3 ≤ (2*h+1)*p := hp.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨q, bound⟩ := DeviceClique.compress _ large
  refine ⟨max 3 q, le_max_left _ _, ?_⟩
  rintro E M _ _ U V lack ⟨C, _, t, W, Z, pol, edit, raw, _⟩
  have old := DeviceClique.edit W Z p h (lack.change pol) edit
  have new := bound Z V old raw.raw
  exact ⟨fun m ↦ new.1 (smaller_clique (le_max_right _ _) m),
    fun m ↦ new.2 (smaller_clique (le_max_right _ _) m)⟩

theorem stableExclusion : StableExclusion := by
  intro p h hp
  obtain ⟨q, hq, a⟩ := excluded_step p h hp
  obtain ⟨r, hr, b⟩ := excluded_step q h hq
  exact ⟨r, hr, fun U V W lack one two ↦ b V W (a U V lack one) two⟩

theorem compressionStability : CompressionStability :=
  ⟨compressionBound, idleStep, stableSteps, stableExclusion⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
