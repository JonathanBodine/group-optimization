import GeneralDeltaChallenges.Localization
import GeneralDeltaIP.Atoms.Results

/-!
# A marked item on a private side of a gate

Pair a crossing with a zero-value solution of the opposite trace.
Splitting their sum along the gate preserves nonnegativity on the
original coordinates. Some summand is marked, and so is at least
one atom of its conformal decomposition.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Crossing

open Finset Matrix Gain

variable {N n e : ℕ} {D : Arena N n e} {R L S : Finset (Fin n)}
  {u v w : Fin n → ℤ}

/-- A conformal atom retains the mark and respects original capacities. -/
theorem marked_item (work : D.Work R u) (mark : ¬ (D.p : ℤ) ∣ D.val u) :
    ∃ x, D.Item R x ∧ ∀ a, 0 ≤ x a ∧ x a ≤ u (D.π a) := by
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization D.E D.tu u work.ker
  have marked : ∃ i, ¬ (D.p : ℤ) ∣ D.val (f i) := by
    have val : D.val u = ∑ i, D.val (f i) := by
      unfold Arena.val
      rw [← dotProduct_sum]
      congr 1
      funext a
      simp only [Finset.sum_apply, Function.comp_apply, total]
    by_contra! all
    exact mark (val.symm ▸ dvd_sum fun i _ ↦ all i)
  obtain ⟨i, hi⟩ := marked
  have onR : On R (f i) := by
    intro a ha
    have fit := box i a
    simp [work.on a ha] at fit
    exact le_antisymm fit.2 fit.1
  have fit (a) : 0 ≤ f i (D.π a) ∧ f i (D.π a) ≤ u (D.π a) := by
    simpa only [min_eq_left (work.pos a), max_eq_right (work.pos a)] using box i (D.π a)
  exact ⟨f i ∘ D.π, ⟨f i, ⟨(atoms i).ker, onR, fun a ↦ (fit a).1⟩, atoms i, hi, rfl⟩, fit⟩

private theorem side_item (work : D.Work R u) (apart : Disjoint L S)
    (ker : D.E *ᵥ v = 0) (left : On L v) (right : On S w) (sum : v + w = u)
    (mark : ¬ (D.p : ℤ) ∣ D.val v) :
    ∃ x, D.Item (R ∩ L) x ∧ ∀ a, 0 ≤ x a ∧ x a ≤ u (D.π a) := by
  have same (a) (ha : a ∈ L) : v a = u a := by
    simpa [right a (disjoint_left.mp apart ha)] using congrFun sum a
  have inside : On (R ∩ L) v := by
    intro a ha
    by_cases h : a ∈ L
    · exact (same a h).trans (work.on a fun hr ↦ ha (mem_inter.mpr ⟨hr, h⟩))
    exact left a h
  have fit (a) : 0 ≤ v (D.π a) ∧ v (D.π a) ≤ u (D.π a) := by
    by_cases h : D.π a ∈ L
    · rw [same _ h]
      exact ⟨work.pos a, le_rfl⟩
    rw [left _ h]
    exact ⟨le_rfl, work.pos a⟩
  obtain ⟨x, item, le⟩ := marked_item (D := D) ⟨ker, inside, fun a ↦ (fit a).1⟩ mark
  exact ⟨x, item, fun a ↦ ⟨(le a).1, (le a).2.trans (fit a).2⟩⟩

/-- Pairing opposite traces produces a witness on one of the two shores. -/
theorem pair (g : D.Gate) {t : Transfer} (hu : D.Work R u) (hv : D.Work R v)
    (mark : ¬ (D.p : ℤ) ∣ D.val u) (zero : D.val v = 0)
    (ht : u ∘ g.σ = t) (hop : v ∘ g.σ = -t) :
    ∃ x, (D.Item (R ∩ g.L) x ∨ D.Item (R ∩ g.R) x) ∧
      ∀ a, 0 ≤ x a ∧ x a ≤ u (D.π a) + v (D.π a) := by
  have work : D.Work R (u + v) :=
    ⟨by rw [mulVec_add, hu.ker, hv.ker, add_zero],
      fun a h ↦ by simp [hu.on a h, hv.on a h], fun a ↦ add_nonneg (hu.pos a) (hv.pos a)⟩
  have trace : (u + v) ∘ g.σ = 0 := by
    change u ∘ g.σ + v ∘ g.σ = 0
    rw [ht, hop, add_neg_cancel]
  obtain ⟨z, y, kz, ky, left, right, sum⟩ := g.split _ work.ker trace
  by_cases hz : (D.p : ℤ) ∣ D.val z
  · have hy : ¬ (D.p : ℤ) ∣ D.val y := by
      intro hy
      apply mark
      have add (x y) : D.val (x + y) = D.val x + D.val y :=
        dotProduct_add _ (x ∘ D.π) (y ∘ D.π)
      simpa only [← add z y, sum, add u v, zero, add_zero] using dvd_add hz hy
    obtain ⟨x, item, le⟩ := side_item work g.apart.symm ky right left
      ((add_comm y z).trans sum) hy
    exact ⟨x, Or.inr item, le⟩
  obtain ⟨x, item, le⟩ := side_item work g.apart kz left right sum hz
  exact ⟨x, Or.inl item, le⟩

end GroupOptimization.GeneralDeltaIP.Packing.Crossing
