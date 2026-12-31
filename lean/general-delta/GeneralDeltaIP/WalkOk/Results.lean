import GeneralDeltaIP.WalkRows.Results
import GeneralDeltaIP.EdgeMass.Results

/-! # Validity of the odd-walk program

The two orientations of an edge cancel the parity potentials in
any recession direction. Charging endpoint fares to supporting
edges then bounds the objective.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix WalkLP
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

private theorem recession_edge {R : Col V → ℚ}
    (rec : (model G A w).A.map (Int.castRingHom ℚ) *ᵥ R ≤ 0)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (e : G.adj x y) :
    0 ≤ R (.inl x) + R (.inl y) := by
  have fwd : arc G A (x,false) (y,true) := ⟨hx, hy, e, by simp⟩
  have bwd : arc G A (y,true) (x,false) := ⟨hy, hx, G.sym e, by simp⟩
  have h := rec (.inr (x,(x,false),(y,true)))
  have k := rec (.inr (x,(y,true),(x,false)))
  rw [step_row, ite_eq_left fwd, Pi.zero_apply] at h
  rw [step_row, ite_eq_left bwd, Pi.zero_apply] at k
  linarith

theorem validModel : ValidModel := by
  rintro V _ G A w ⟨μ, loads, hw⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let X : Col V → ℚ := Sum.elim (fun _ ↦ 1) (fun r ↦ if r.2.2 then -1 else 1)
    refine ⟨X, ?_⟩
    rintro (z | ⟨z, ⟨x,d⟩, ⟨y,b⟩⟩)
    · rw [root_row]
      norm_num [X, model]
    · rw [step_row]
      split <;> cases d <;> cases b <;> norm_num [X, model]
  · intro R rec
    have bound : 0 ≤ ∑ x, mass μ x * R (.inl x) := by
      rw [chargeSum μ (fun x ↦ R (.inl x))]
      refine sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_
      by_cases zero : μ x y = 0
      · simp [zero]
      obtain ⟨hx, hy, e⟩ := loads.supported x y zero
      exact mul_nonneg (loads.nonneg x y) (recession_edge rec hx hy e)
    rw [dotProduct, Fintype.sum_sum_type]
    simpa [model, neg_mul, hw] using bound
  · rintro (z | ⟨z,u,v⟩) (x | p) <;>
      simp only [model, of_apply, entries, WalkLP.unit] <;> (try split_ifs) <;> decide

end GroupOptimization.GeneralDeltaIP.Stable
