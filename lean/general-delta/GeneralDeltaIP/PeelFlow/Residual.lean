import GeneralDeltaIP.PeelFlow.Amount
import GeneralDeltaIP.WalkUnit.Results

/-! # Residual conservation and progress

A thin path has unit divergence at its ends. Subtracting its
bottleneck reduces demand by that amount and either finishes the
extraction or removes at least one arc from the positive support.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Peel

open Finset
open scoped Classical

variable {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
  {f : Node V → Node V → ℤ}

theorem path_spec (route_ok : ThinRoute) (h : Flow f z k) (pos : 0 < k) :
    path L z f ⊆ live f ∧ Thin (path L z f) (z,false) (z,true) :=
  route_ok L.node _ _ _ (flowReach h pos)

private theorem subtract {D : Finset (Node V × Node V)} (h : Flow f z k)
    (thin : Thin D (z,false) (z,true)) :
    Flow (fun u v ↦ f u v - amount k f D * pulse D u v) z (k - amount k f D) := by
  refine ⟨sub_nonneg.mpr (amount_le ..), ?_, ?_⟩
  · intro u v
    apply sub_nonneg.mpr
    by_cases e : (u,v) ∈ D
    · simpa [pulse,e] using amount_le_arc k f e
    simpa [pulse,e] using h.2.1 u v
  intro u
  let δ := amount k f D
  calc
    _ = (∑ v, (f u v - f v u)) - δ * ∑ v, (pulse D u v - pulse D v u) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [mul_sub,sub_sub_sub_comm]
    _ = _ := by
      rw [h.2.2, thinPulse thin]
      by_cases s : u = (z,false) <;> by_cases t : u = (z,true) <;>
        simp [s,t,δ]
      omega

theorem next_spec (route_ok : ThinRoute) (h : Flow f z k) :
    let p := next L z k f
    Flow p.2 z p.1 ∧ p.1 ≤ k ∧ p.2 ≤ f := by
  rcases h.1.eq_or_lt with eq | pos
  · subst k
    rw [next_zero L z h.2.1]
    exact ⟨h,le_rfl,le_rfl⟩
  obtain ⟨sub,thin⟩ := path_spec L route_ok h pos
  have a := (amount_pos pos sub).le
  refine ⟨subtract h thin,sub_le_self _ a,fun u v ↦ sub_le_self _ (mul_nonneg a ?_)⟩
  unfold pulse
  split
  · exact zero_le_one
  exact le_rfl

theorem next_progress (route_ok : ThinRoute) (h : Flow f z k) (pos : 0 < k)
    (more : 0 < (next L z k f).1) :
    (live (next L z k f).2).card < (live f).card := by
  obtain ⟨sub,_⟩ := path_spec L route_ok h pos
  refine card_lt_card ⟨live_mono (next_spec L route_ok h).2.2, ?_⟩
  intro rev
  rcases amount_eq k f (path L z f) with eq | ⟨⟨u,v⟩,e,eq⟩
  · simp [next,eq] at more
  have he := mem_live.mp (rev (sub e))
  change 0 < f u v - amount k f (path L z f) * pulse (path L z f) u v at he
  change f u v = _ at eq
  rw [pulse, ite_eq_left e, mul_one, eq, sub_self] at he
  exact lt_irrefl _ he

theorem residual : ThinRoute → Residual := by
  intro route_ok V _ L z k f h j
  have all (t : ℕ) :
      let p := state L z k f t
      Flow p.2 z p.1 ∧ p.1 ≤ k ∧ p.2 ≤ f := by
    induction t with
    | zero => exact ⟨h,le_rfl,le_rfl⟩
    | succ t ih =>
      obtain ⟨step,small,le⟩ := next_spec L route_ok ih.1
      exact ⟨step,small.trans ih.2.1,le.trans ih.2.2⟩
  obtain ⟨flow,small,le⟩ := all j
  refine ⟨flow,small,le,fun pos ↦ ?_⟩
  obtain ⟨sub,thin⟩ := path_spec L route_ok flow pos
  exact ⟨thin,sub.trans (live_mono le)⟩

end GroupOptimization.GeneralDeltaIP.Stable.Peel
