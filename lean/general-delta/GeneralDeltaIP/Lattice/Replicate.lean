import GeneralDeltaIP.Lattice.Bits

/-!
# Replication preserves optimization

The construction takes a numbered group and a Paper II equation instance.
The binary problem uses the same group and is represented in the same input
type. Both the feasibility projection and the expansion are explicit.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice.Bits

open Matrix

variable {D : Center.Data} {w : Fin D.n → ℕ}

theorem cost_replicate (D : Center.Data) (w : Fin D.n → ℕ) (y : Fin (total w) → ℤ) :
    IP.evaluate (replicate D w).problem.c y = IP.evaluate D.problem.c (collect w y) :=
  evaluate w D.problem.c y

theorem window_iff (h : Window D w) (x : Fin D.n → ℤ) :
    IP.Within D.sys.lower D.sys.upper x ↔ ∀ i, 0 ≤ x i ∧ x i ≤ (w i : ℤ) := by
  constructor
  · exact fun ⟨hl, hu⟩ i ↦ ⟨hl i _ (h.1 i), hu i _ (h.2 i)⟩
  · intro hx
    constructor
    · intro i a ha
      rw [h.1, Option.some.injEq] at ha
      exact ha ▸ (hx i).1
    · intro i a ha
      rw [h.2, Option.some.injEq] at ha
      exact ha ▸ (hx i).2

theorem binary_within_iff (y : Fin (total w) → ℤ) :
    IP.Within (replicate D w).sys.lower (replicate D w).sys.upper y ↔
      Allowed (w := w) (y ∘ (enumerate w).symm) := by
  rw [allowed_iff]
  constructor
  · exact fun ⟨hl, hu⟩ j ↦ ⟨hl j _ rfl, hu j _ rfl⟩
  · intro hy
    constructor
    · intro j a ha
      rw [← Option.some.inj ha]
      exact (hy j).1
    · intro j a ha
      rw [← Option.some.inj ha]
      exact (hy j).2

theorem feasible_iff (h : Window D w) (y : Fin (total w) → ℤ) :
    (replicate D w).problem.Feasible y ↔
      Allowed (w := w) (y ∘ (enumerate w).symm) ∧ D.problem.Feasible (collect w y) := by
  have hb := binary_within_iff (D := D) (w := w) y
  have he := mulVec w D.sys.T y
  have hg := evaluate w D.L.γ y
  constructor
  · rintro ⟨⟨hy, hw⟩, ht⟩
    have ha := hb.mp hw
    exact ⟨ha, ⟨he.symm.trans hy, (window_iff h _).mpr (count_bounds ha)⟩, hg.symm.trans ht⟩
  · rintro ⟨ha, ⟨hx, _⟩, ht⟩
    exact ⟨⟨he.trans hx, hb.mpr ha⟩, hg.trans ht⟩

theorem feasible_expand (h : Window D w) {x : Fin D.n → ℤ} (hx : D.problem.Feasible x) :
    (replicate D w).problem.Feasible (expand w x) ∧ collect w (expand w x) = x := by
  have hb := (window_iff h _).mp hx.1.2
  rw [feasible_iff h, allowed_iff, collect_expand hb]
  exact ⟨⟨expand_bounds (fun i ↦ (hb i).2), hx⟩, rfl⟩

theorem feasible_projection (h : Window D w) (x : Fin D.n → ℤ) :
    D.problem.Feasible x ↔ ∃ y, (replicate D w).problem.Feasible y ∧ collect w y = x := by
  constructor
  · exact fun hx ↦ ⟨_, feasible_expand h hx⟩
  · rintro ⟨y, hy, rfl⟩
    exact ((feasible_iff h y).mp hy).2

theorem not_unbounded (x d : Fin (total w) → ℤ) :
    ¬ (replicate D w).problem.Correct (.unbounded x d) := by
  rintro ⟨_, ⟨⟨_, hl, hu⟩, _⟩, hd⟩
  have hz : d = 0 := funext fun j ↦ le_antisymm (hu j _ rfl) (hl j _ rfl)
  change IP.evaluate (D.problem.c ∘ label w) d < 0 at hd
  rw [hz] at hd
  simp [IP.evaluate] at hd

theorem correct_recover (h : Window D w) (a : IP.Answer (total w))
    (ha : (replicate D w).problem.Correct a) : D.problem.Correct (recover w a) := by
  cases a with
  | infeasible => exact fun _ hx ↦ ha _ (feasible_expand h hx).1
  | optimal y =>
    refine ⟨((feasible_iff h y).mp ha.1).2, fun x hx ↦ ?_⟩
    obtain ⟨hf, he⟩ := feasible_expand h hx
    have hc := ha.2 _ hf
    rw [cost_replicate, cost_replicate, he] at hc
    exact hc
  | unbounded x d => exact (not_unbounded x d ha).elim

theorem exactReplication : ExactReplication :=
  fun D w h ↦ ⟨feasible_projection h, cost_replicate D w, correct_recover h⟩

end GroupOptimization.GeneralDeltaIP.Lattice.Bits
