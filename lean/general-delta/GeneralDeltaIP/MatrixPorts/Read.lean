import GeneralDeltaIP.MatrixPorts.Slots

/-!
# Reading a matrix word through its slots

A visible solution pays at some singleton slot, giving a nonempty
charge. Conversely any admissible word has a nonzero slot and
satisfies all local feasibility conditions.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

open Finset Matrix

open Assembly Rules

variable {I : Type} {a n r c K : ℕ} {P : (Fin n → ℝ) → Prop}
    {D : Ports I a n} {A : Matrix (Fin r) (Fin a) ℤ}

namespace Slots

variable (L : Slots D) (e : Fin c ≃ L.rules.Token)

def tag (t : Fin c) := D.tag (L.owner (e t).val) 0

theorem visible (v : D.Valid (.matrix r A) K P) (y : Fin n → ℝ) (hy : P y) :
    ∃ S, Admits A e S ∧ ∀ t ∈ S, y (L.tag e t) ≠ 0 := by
  obtain ⟨x, feasible, tiny, active⟩ := v.visible y hy
  have paid : ∃ j, ¬ L.rules.ok j (-x j) := by
    obtain ⟨i, _, hn⟩ := v.nontrivial x feasible
    rcases L.all i with none | ⟨j, rfl⟩
    · rw [none, neg_zero] at hn
      exact (hn (v.zero i)).elim
    refine ⟨j, ?_⟩
    rw [L.ok, map_neg, ← L.read]
    exact hn
  let S := univ.filter (fun t ↦ x (e t).val ≠ 0)
  refine ⟨S, ⟨x, (matrix_kernel x).mp feasible.1, ?_, paid⟩, ?_⟩
  · intro j
    have bound : |x j| ≤ 1 := by
      have h := tiny (L.owner j)
      rw [L.read] at h
      exact h 0
    have ok : L.rules.ok j (x j) := by
      rw [L.ok, ← L.read]
      exact feasible.2.1 _
    refine ⟨bound, ok, fun hn ↦ ?_⟩
    have cost : L.rules.Cost j (x j) := ⟨bound, ok, hn⟩
    let t : L.rules.Token := ⟨j, x j, cost⟩
    refine ⟨e.symm t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [e.apply_symm_apply]
      exact cost.ne
    · rw [e.apply_symm_apply]
  · intro t ht
    have h : D.read x (L.owner (e t).val) 0 ≠ 0 := by
      rw [L.read]
      exact (mem_filter.mp ht).2
    exact abs_ne_zero.mp ((active _ _ h).trans_ne one_ne_zero)

theorem feasible (v : D.Valid (.matrix r A) K P) {S : Finset (Fin c)} {x : Fin a → ℤ}
    (ker : A *ᵥ x = 0) (fits : ∀ j, Fits e S j (x j)) (paid : ∃ j, ¬ L.rules.ok j (-x j)) :
    D.Feasible (.matrix r A) x := by
  refine ⟨(matrix_kernel x).mpr ker, ?_, ?_⟩
  · intro i
    rcases L.all i with none | ⟨j, rfl⟩
    · rw [none]
      exact v.zero i
    rw [L.read, ← L.ok]
    exact (fits j).2.1
  · obtain ⟨j, hn⟩ := paid
    refine ⟨L.owner j, fun hz ↦ hn ?_⟩
    rw [L.ok, map_neg, ← L.read, hz, neg_zero]
    exact v.zero _

end Slots

end GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts
