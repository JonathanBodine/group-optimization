import GeneralDeltaChallenges.RepairPinned
import GeneralDeltaIP.RepairFinish.Results
import GeneralDeltaIP.PairGeneration.Results
import GeneralDeltaIP.CliqueRepair.Parity

/-! # Pinned comparisons and repair with arbitrary initial parity -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Binary Relations Module Block

theorem converse : Converse := by
  rintro E M _ _ T k ⟨R, _, gen, cost⟩ D
  refine ⟨attainable R D, gen D, ?_⟩
  exact (distance_map_le (center T (Sum.inl '' D)) (center R (Sum.inl '' D))
    (marks E M)).trans ((distance_inf_le T R _).trans cost)

theorem pinnedRepair_of_limit (bd : BoundPinned) : PinnedRepair := by
  intro E M _ _ T k even pins
  exact evenRepair T (3*k) even (bd T k pins)

theorem zeroLimit_of_bound (bd : BoundPinned) : ZeroLimit := by
  intro E M _ _ T
  constructor
  · intro limit
    apply (pairCriterion T).mpr
    intro x elem
    rw [← size_output]
    by_contra! long
    obtain ⟨L, sec, three, _, rank⟩ := elementaryLine T (output E M) 2 le_rfl x elem long
    exact Nat.not_succ_le_zero 0 (rank.ge.trans (limit L sec three))
  intro gen
  have pins : pinned T 0 := fun D ↦ ⟨_, gen D, (distance_self _).le⟩
  exact bd T 0 pins

private theorem evenPins {E M : Type} [Fintype M] {T : Relations.Rel E M} {k : ℕ}
    (pins : pinned T k) : pinned (Parity.evenPart T) k := by
  intro D
  have eq : attainable (Parity.evenPart T) D =
      attainable T D ⊓ LinearMap.ker (Parity.total M) := by
    ext y
    constructor
    · rintro ⟨x, ⟨⟨hx, he⟩, pin⟩, rfl⟩
      exact ⟨⟨x, ⟨hx, pin⟩, rfl⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp he)⟩
    rintro ⟨⟨x, ⟨hx, pin⟩, rfl⟩, he⟩
    exact ⟨x, ⟨⟨hx, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp he)⟩, pin⟩, rfl⟩
  obtain ⟨W, gen, cost⟩ := pins D
  rw [eq]
  exact ⟨_, Parity.generated gen, (distance_inf_le _ _ _).trans cost⟩

theorem generalRepair_of_even (rep : PinnedRepair) : GeneralRepair := by
  intro E M _ _ T k pins
  have even : EvenMarks (Parity.evenPart T) := fun _ hx ↦ LinearMap.mem_ker.mp hx.2
  obtain ⟨R, good, gen, cost⟩ := rep _ k even (evenPins pins)
  have one : distance T (Parity.evenPart T) ≤ 1 := by
    let f := (Parity.total M).comp (marks E M)
    change distance T (T ⊓ LinearMap.ker f) ≤ 1
    rw [distance_comm, distance_of_le inf_le_left, ← finrank_map_add_finrank_inf_ker T f,
      Nat.add_sub_cancel]
    simpa only [finrank_self] using (T.map f).finrank_le
  exact ⟨R, good, gen, (distance_triangle _ _ _).trans (Nat.add_le_add one cost)⟩

end GroupOptimization.GeneralDeltaIP.PairRepair
