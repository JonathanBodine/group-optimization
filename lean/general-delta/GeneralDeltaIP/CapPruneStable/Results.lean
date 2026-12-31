import GeneralDeltaChallenges.CapPruneStable
import GeneralDeltaIP.GridTransfer.Results
import GeneralDeltaIP.PruneTriple.Results

/-! # Stability from three disjoint copies -/

namespace GroupOptimization.GeneralDeltaIP.CapPrune

open Binary Relations Prune Module Submodule

variable {F : ℕ → Type} [∀ n, Fintype (F n)] {B : ∀ n, Space (F n)} {g : ℕ → ℕ}

private theorem one (pack : ∀ m, HasMinor (B (g m)) (triples (B m)))
    {E : Type} [Fintype E] {U V : Space E} {m : ℕ} (dist : distance U V ≤ 1)
    (minor : HasMinor U (B (g m))) : HasMinor V (B m) := by
  have same : triples (B m) = Grid.repeated (B m) 3 := by
    ext x
    rw [Grid.repeated,Submodule.mem_iInf]
    rfl
  have big := minor.trans (pack m)
  rw [same] at big
  obtain ⟨Y,hy,near⟩ := Grid.transferMinor U V _ big
  exact hy.trans (Grid.goodBlock _ _ _ (by omega))

/-- Across an inclusion we can move either way, paying one iteration of
the packing function for each additional generator. -/
private theorem inclusion (pack : ∀ m, HasMinor (B (g m)) (triples (B m)))
    {E : Type} [Fintype E] (k m : ℕ) {U V : Space E} (sub : U ≤ V)
    (dim : finrank (ZMod 2) V ≤ finrank (ZMod 2) U + k) :
    (HasMinor U (B (g^[k] m)) → HasMinor V (B m)) ∧
    (HasMinor V (B (g^[k] m)) → HasMinor U (B m)) := by
  induction k generalizing U m with
  | zero =>
    rw [Nat.add_zero] at dim
    rw [Submodule.eq_of_le_of_finrank_le sub dim]
    exact ⟨id,id⟩
  | succ k ih =>
    obtain ⟨W,right,d,small⟩ : ∃ W : Space E, W ≤ V ∧
        distance U W ≤ 1 ∧ finrank (ZMod 2) V ≤ finrank (ZMod 2) W + k := by
      by_cases rev : V ≤ U
      · rw [le_antisymm sub rev]
        exact ⟨V,le_rfl,by simp,Nat.le_add_right _ _⟩
      obtain ⟨v,hv,out⟩ := Set.not_subset.mp rev
      have rank := finrank_sup_span_singleton (show v ∉ U from out)
      refine ⟨U ⊔ span (ZMod 2) {v},
        sup_le sub ((span_singleton_le_iff_mem v V).mpr hv),?_,by omega⟩
      rw [distance_of_le le_sup_left,rank]
      omega
    constructor
    · rw [Function.iterate_succ_apply']
      exact fun h ↦ (ih m right small).1 (one pack d h)
    rw [Function.iterate_succ_apply]
    rw [distance_comm] at d
    exact fun h ↦ one pack d ((ih (g m) right small).2 h)

theorem tripleStability : TripleStability := by
  intro F _ B copies k m
  choose g pack using copies
  refine ⟨g^[k] (g^[k] m),?_⟩
  intro E _ U V d minor
  obtain ⟨left,right⟩ := (distance_le_iff U V).mp d
  have middle := (inclusion pack k (g^[k] m) inf_le_left left).2 minor
  exact (inclusion pack k m inf_le_right right).1 middle

theorem stableGrid : StableGrid := tripleStability _ _ threeGrids

theorem stableCone : StableCone := tripleStability _ _ threeCones

end GroupOptimization.GeneralDeltaIP.CapPrune
