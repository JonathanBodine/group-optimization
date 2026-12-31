import GeneralDeltaChallenges.Potential
import GeneralDeltaIP.Glue.Signing
import GeneralDeltaIP.GroundAnchors.Results
import GeneralDeltaIP.Pulse.Results

/-! # The oriented pulse block

Keep one literal from each pair, setting unused rows to zero.
The parity signing counts the chosen endpoints, with an opposite
sign on reversed literals. Coherence prevents two contributions
of the same sign in a column.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular

open Matrix Finset Polyhedra Verifier Binary.Glue
open scoped Classical

variable {V : Type} {N h : ℕ} {D : Wiring V N} {X : Finset V}

def pulses (D : Wiring V N) (X : Finset V) : Matrix V (Fin N) ℤ :=
  Matrix.of fun v ↦ if v ∈ X then D.pulse v else 0

theorem pulse_off {B : Finset (Fin N)} (core : D.Core B) (v : V)
    (i : Fin N) (hi : i ∈ B) : pulses D X v i = 0 := by
  obtain ⟨src, dst⟩ := core i hi
  simp [pulses, ite_apply, Wiring.pulse, src, dst]

private theorem parity (coh : D.graph.Coherent X) (x : V → ℤ) (i : Fin N) :
    let b := fun v ↦ if v ∈ X then x v % 2 else 0
    Ternary ((b (D.dst i) - b (D.rev (D.dst i))) - (b (D.src i) - b (D.rev (D.src i)))) := by
  intro b
  have bounds (v) : 0 ≤ b v ∧ b v ≤ 1 := by unfold b; split <;> omega
  have := bounds (D.src i)
  have := bounds (D.rev (D.src i))
  have := bounds (D.dst i)
  have := bounds (D.rev (D.dst i))
  unfold Ternary
  by_cases src : D.rev (D.src i) = D.src i
  · rw [src]; omega
  by_cases dst : D.rev (D.dst i) = D.dst i
  · rw [dst]; omega
  have adj : D.graph.adj (D.src i) (D.dst i) := .inl ⟨src, dst, i, .inl ⟨rfl, rfl⟩⟩
  have noPair (u v) (e : D.graph.adj u v) : b u = 0 ∨ b (D.rev v) = 0 := by
    by_cases hu : u ∈ X
    · exact .inr (ite_eq_right (coh.2 _ hu _ e))
    exact .inl (ite_eq_right hu)
  have := noPair _ _ adj
  have := noPair _ _ (D.graph.symm adj)
  omega

theorem pulses_tu [Fintype V] (coh : D.graph.Coherent X) : (pulses D X).IsTotallyUnimodular := by
  rw [tu_iff_rows]
  intro x
  refine ⟨fun v ↦ x v % 2, fun v ↦ ?_, fun i ↦ ?_⟩
  · change Matches (x v % 2) (x v)
    unfold Matches Ternary
    omega
  have eq : activity (pulses D X) (fun v ↦ x v % 2) i =
      ∑ v ∈ X, D.pulse v i * (x v % 2) := by
    simp [activity, pulses, ite_apply, ite_mul]
  rw [eq]
  simpa [Wiring.pulse, sub_mul, sum_sub_distrib, ite_mul] using parity coh x i

end GroupOptimization.GeneralDeltaIP.Gain.PotentialRegular
