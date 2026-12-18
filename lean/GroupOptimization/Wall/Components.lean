module

public import GroupOptimization.Wall.Sum
public import GroupOptimization.Wall.Localization
import all GroupOptimization.EP.QuotientWallBridge

/-!
# Generating strong components

In a minimal counterexample to the square-sum budget, one strong
component after a small deletion contains all surviving nonzero
cycles. Its cycle gains generate the entire group.
-/

namespace GroupOptimization.Wall

open LinkageWall BrambleWall RootedWall GainGraphs WallAccess PackingTransversals Finset
open scoped Classical

universe u v z

variable {V : Type u} {E : Type v} {G : Type z} [AddCommGroup G]
  {D : GainMultidigraph V E G} {X : Finset V} {k S : ℕ}

/-- The cycle gains supported on Q are contained in no proper subgroup. -/
@[expose] public def Generates (D : GainMultidigraph V E G) (Q : Finset V) : Prop :=
  ∀ H : AddSubgroup G, H ≠ ⊤ → ∃ C : SimpleCycle D, C.verts ⊆ Q ∧ C.gain ∉ H

variable [Fintype V] [Fintype E] [Fintype G]

public structure Critical (D : GainMultidigraph V E G) (k S : ℕ) : Prop where
  card : (gainSpectrum D).ncard = k
  failure : ¬ SolvedAt D univ (budget (Fintype.card G) k S)
  induction : Earlier.{u,v,z} (Fintype.card G) k S

namespace Critical

omit [Fintype E] in
public theorem bounds (h : Critical D k S) : 2 ≤ k ∧ k ≤ Fintype.card G :=
  h.card ▸ order_bounds h.failure

omit [Fintype E] in
public theorem persists (h : Critical D k S) (hx : X.card ≤ 2*S) :
    ∃ C : SimpleCycle D, C.verts ⊆ univ \ X ∧ C.gain ≠ 0 := by
  apply nonzero_of_unsolved (b := 0)
  intro hs
  apply h.failure
  apply hs.prepend.mono
  have h₁ : 2 ≤ Fintype.card G := h.bounds.1.trans h.bounds.2
  have h₂ := budget_mono (S := S) h₁ h.bounds.1
  unfold budget at h₂ ⊢
  omega

omit [Fintype E] in
private theorem expensive (h : Critical D k S) (hx : X.card < S) :
    ¬ SolvedAt D (univ \ X) (2 * budget (Fintype.card G / 2) k S) := by
  intro hs
  exact h.failure (hs.prepend.mono ((Nat.add_le_add_right hx.le _).trans
    (budget_halves (h.bounds.1.trans h.bounds.2) (le_trans (by decide) h.bounds.1))))

private theorem concentrated (h : Critical D k S) (hx : X.card < S) :
    Generates D (univ \ X) ∧ period (spectrumOn D (univ \ X)) = ⊥ := by
  have hl := (Set.ncard_le_ncard (region_le D (univ \ X))).trans_eq h.card
  constructor
  · intro H hp
    by_contra! hn
    have hh := h.induction.subgroup hl H hp (trapped_iff.mp hn)
    exact h.expensive hx (hh.mono (Nat.le_mul_of_pos_left _ (by decide)))
  · by_contra hp
    apply h.expensive hx
    apply h.induction.periodic hl _ hp
    intro he
    exact nonfull_of_unsolved h.failure (Set.eq_univ_of_forall fun g ↦
      region_le D (univ \ X) (he ▸ Set.mem_univ g))

end Critical

omit [Fintype E] in
/-- Concentration of the nonzero cycle gains suffices. The proof does
not depend on how the two sides of a separation were bounded. -/
public theorem center_of_inseparable
    (alive : ∃ C : SimpleCycle D, C.verts ⊆ univ \ X ∧ C.gain ≠ 0)
    (hall : Generates D (univ \ X))
    (whole : ∀ {A B : Finset V}, Disjoint A B → A ⊆ univ \ X → B ⊆ univ \ X →
      (∀ C : SimpleCycle D, C.verts ⊆ univ \ X → C.verts ⊆ A ∨ C.verts ⊆ B) →
      2 ≤ (spectrumOn D A).ncard → 2 ≤ (spectrumOn D B).ncard → False) :
    ∃ Q, IsSCCAfter D.digraph X Q ∧ Generates D Q ∧
      ∀ C : SimpleCycle D, C.verts ⊆ univ \ X → C.gain ≠ 0 → C.verts ⊆ Q := by
  obtain ⟨Z,hZ,hg⟩ := alive
  let Q := component D.digraph X Z.start
  have hc : IsSCCAfter D.digraph X Q :=
    component_spec (mem_sdiff.mp (hZ (cycle_start_mem Z))).2
  have hQ : Q ⊆ univ \ X :=
    fun _ hv ↦ mem_sdiff.mpr ⟨mem_univ _,(scc_mem hc hv).1⟩
  have inside (C : SimpleCycle D) (hC : C.verts ⊆ univ \ X) (u v : V)
      (hu : u ∈ C.verts) (hv : v ∈ C.verts) : DirectedPaths.WalkAvoiding D.digraph u v X :=
    reach_iff_avoiding.mp (cycle_reaches C
      (fun _ hw ↦ (mem_sdiff.mp (hC ((cycle_visit C).mp hw))).2) hu hv)
  have hz : Z.verts ⊆ Q := fun v hv ↦ mem_filter.mpr ⟨mem_univ _,
    inside Z hZ _ _ (cycle_start_mem Z) hv,inside Z hZ _ _ hv (cycle_start_mem Z)⟩
  let B := (univ \ X) \ Q
  have sep (C : SimpleCycle D) (hC : C.verts ⊆ univ \ X) :
      C.verts ⊆ Q ∨ C.verts ⊆ B := by
    by_cases hit : ∃ v ∈ C.verts, v ∈ Q
    · obtain ⟨v,hv,hq⟩ := hit
      exact Or.inl fun u hu ↦ ((scc_mem hc hq).2 u).mpr
        ⟨inside C hC _ _ hv hu,inside C hC _ _ hu hv⟩
    · exact Or.inr fun v hv ↦ mem_sdiff.mpr ⟨hC hv,fun hq ↦ hit ⟨v,hv,hq⟩⟩
  have allQ (C : SimpleCycle D) (hC : C.verts ⊆ univ \ X) (hn : C.gain ≠ 0) :
      C.verts ⊆ Q := by
    by_contra no
    have hd : Disjoint Q B := disjoint_left.mpr fun _ hv hb ↦ (mem_sdiff.mp hb).2 hv
    exact whole hd hQ sdiff_subset sep (nontrivial_region hz hg)
      (nontrivial_region ((sep C hC).resolve_left no) hn)
  refine ⟨Q,hc,?_,allQ⟩
  intro H hp
  obtain ⟨C,hC,hn⟩ := hall H hp
  exact ⟨C,allQ C hC (fun he ↦ hn (he ▸ H.zero_mem)),hn⟩

namespace Critical

public theorem center (h : Critical D k S) (hx : X.card < S) :
    ∃ Q, IsSCCAfter D.digraph X Q ∧ Generates D Q ∧
      ∀ C : SimpleCycle D, C.verts ⊆ univ \ X → C.gain ≠ 0 → C.verts ⊆ Q := by
  obtain ⟨hall,hp⟩ := h.concentrated hx
  apply center_of_inseparable (h.persists (X := X) (by omega)) hall
  intro A B hd ha hb sep left right
  obtain ⟨_,hs,ht⟩ := h.induction.split hd ha hb sep left right
    ((Set.ncard_le_ncard (region_le D _)).trans_eq h.card) hp
  exact h.failure (hs.prepend.mono ((Nat.add_le_add_right hx.le _).trans ht))

end Critical
end GroupOptimization.Wall
