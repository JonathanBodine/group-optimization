import GeneralDeltaIP.Improve.Basic
import GeneralDeltaIP.StableValue.Basic

/-! # One LP call preserves a strict gap at the guessed coordinates

The unknown target and the halfway point witness the objective outside
the guessed set. Their contributions there are constant as prices change.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Bid

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : Graph V} {A P U Y : Finset V}
    {w p c : V → ℤ} {m : ℕ} {S : Fin m → Finset V} {Z : Solution V m}

omit [DecidableEq V] in
private theorem expand (w c : V → ℤ) (Z : Solution V m) :
    (∑ i, c i * adjust w Z i) = (Z.p:ℤ) * (∑ i, c i*w i) + ∑ i, c i * shift Z i := by
  simp only [adjust, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
    mul_sum, mul_left_comm (Z.p : ℤ)]

theorem improve : Improve := by
  intro V _ _ m G A P Y U w p c S rep box gap agree Z bound
  let k := alpha G A (w+p)
  have h (j) : (∑ i ∈ S j, (w+p) i) ≤ k := le_alpha (rep.valid j).1 (rep.valid j).2
  have opt := bound.best p box k h
  rw [rate_eq agree box.1,rate_eq agree bound.off] at opt
  have strict : 3*k < (∑ i, coeff Y U i * w i) + ∑ i, coeff Y U i * p i := by
    obtain ⟨T,sub,ind,eq⟩ := attained G A (w+p)
    have step := gap T sub ind
    rw [eq] at step
    simpa only [Pi.add_apply,mul_add,sum_add_distrib] using step
  have gain := mul_lt_mul_of_pos_left strict (show 0 < (Z.p : ℤ) by exact_mod_cast bound.pos)
  intro T sub ind
  rw [expand]
  linarith only [rep.above bound sub ind,opt,gain]

end GroupOptimization.GeneralDeltaIP.Stable.Bid
