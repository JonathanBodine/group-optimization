import GeneralDeltaIP.Paper6.AssemblyRun
import GeneralDeltaIP.Paper1.Solver

/-! # Theorem 6.1(1), localization

This proof uses the independent verified solver of Theorem 1.5 on each
cap-bounded component. Thus it can give a singleton box in the bounded
case without finding a continuous optimizer. -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {D g : ℕ}

private theorem localize {n : ℕ} {c : Vec ℤ n} {F R : Vec ℤ n → Prop}
    {ok : Answer n → Prop}
    (none : ok .infeasible → ∀ y, ¬ F y)
    (point : ∀ y, ok (.optimal y) → F y ∧ ∀ z, F z → c ⬝ᵥ z ≤ c ⬝ᵥ y)
    (ray : ∀ y d, ok (.unbounded y d) → F y ∧ R d ∧ d ≠ 0 ∧ 0 < c ⬝ᵥ d)
    {p : ICode} {d e s : ℕ} {x : Value} (run : Solves p d e s x ok) :
    Solves p d e s x (Localized D g F R c) := by
  obtain ⟨t,y,h,calls,time,bits,z,eq,hz⟩ := run
  refine ⟨t,y,h,calls,time,bits,z,eq,?_⟩
  cases z with
  | infeasible => exact none hz
  | unbounded v r => exact ray v r hz
  | optimal v =>
    obtain ⟨hv,best⟩ := point v hz
    refine ⟨fun i ↦ by rw [sub_self]; exact Int.natCast_nonneg _,⟨v,hv,le_rfl,le_rfl⟩,
      fun u _ l r ↦ ?_⟩
    exact (le_antisymm l r) ▸ best

theorem localization : Localization := by
  intro D g hD hg
  have solve := S1.boxSolver D g hD hg
  constructor
  · obtain ⟨p,d,e,run⟩ := solve
    exact ⟨p,d,e,fun I h ↦ localize (fun u ↦ u) (fun _ u ↦ u) (fun _ _ u ↦ u) (run I h)⟩
  obtain ⟨p,d,e,run⟩ := SumBox.solveSum solve
  exact ⟨p,d,e,fun I h ↦ localize (fun u ↦ u) (fun _ u ↦ u) (fun _ _ u ↦ u) (run I h)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6
