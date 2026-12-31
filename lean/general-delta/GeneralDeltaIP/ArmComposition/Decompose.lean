import GeneralDeltaChallenges.Arms
import GeneralDeltaIP.Atoms.Results
import GeneralDeltaIP.RootCount.Positions

/-!
# A binary lift carrying the entire trace

Atomize the positive vector conformally. A zero trace stays zero in
each summand. Otherwise a balanced ternary trace has a positive and
a zero position. Any summand meeting the positive position has value
one there and zero at the zero position, hence has the entire trace.
The remaining positive vector is private.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

namespace Arm

variable {G : Type} [AddCommGroup G] {A : Arm G} {u : Fin A.n → ℤ}

private theorem lift_atom (hu : A.Positive u) {v : Fin A.n → ℤ} (atom : Atom A.E v)
    (box : ∀ a, min 0 (u a) ≤ v a ∧ v a ≤ max 0 (u a)) : A.Lift v := by
  refine ⟨atom.ker, ?_, ?_⟩
  · intro a ha
    have lo := (le_min le_rfl (hu.pos a ha)).trans (box a).1
    have hi := (abs_le.mp (atom.unit a)).2
    omega
  · intro a ha
    have h := box a
    rw [hu.pins a ha] at h
    omega

/-- The private group also contains labels of nonbinary positive vectors
with zero trace, by decomposing them into binary private lifts. -/
theorem Positive.private_label (hu : A.Positive u) (zero : u ∘ A.σ = 0) :
    A.label u ∈ A.privateGroup := by
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization _ A.tu u hu.ker
  have eq : ∑ j, f j = u := by
    funext a
    rw [Finset.sum_apply]
    exact total a
  rw [← eq, map_sum]
  apply A.privateGroup.sum_mem
  intro j _
  refine AddSubgroup.subset_closure ⟨f j, lift_atom hu (atoms j) (box j), ?_, rfl⟩
  funext i
  change f j (A.σ i) = 0
  have h := box j (A.σ i)
  rw [show u (A.σ i) = 0 from congrFun zero i] at h
  omega

private theorem trace_of_hit {t s : Transfer} (root : Root t)
    (bal : s 0 + s 1 + s 2 = 0)
    (fit : ∀ j, min 0 (t j) ≤ s j ∧ s j ≤ max 0 (t j))
    {p r : Fin 3} (hp : t p = 1) (hr : t r = 0) (hit : s p ≠ 0) : s = t := by
  have one := fit p
  have zero := fit r
  rw [hp] at one
  rw [hr] at zero
  apply neg_injective
  apply root.opposite_of_entries hp hr
  · simp only [Pi.neg_apply]
    omega
  · rw [Pi.neg_apply]
    omega
  · rw [Pi.neg_apply]
    omega

theorem Positive.extract_trace (hu : A.Positive u) (small : Tiny (u ∘ A.σ)) :
    ∃ v, A.Lift v ∧ v ∘ A.σ = u ∘ A.σ ∧ A.Positive (u - v) := by
  by_cases zero : u ∘ A.σ = 0
  · refine ⟨0, ⟨mulVec_zero _, fun _ _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩, zero.symm, ?_⟩
    rwa [sub_zero]
  have root : Root (u ∘ A.σ) := ⟨small, A.balance u hu.ker, zero⟩
  obtain ⟨p, r, hp, hr⟩ := root.positions
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization _ A.tu u hu.ker
  have sum : ∑ j, f j (A.σ p) = 1 := (total _).trans hp
  obtain ⟨j, _, hit⟩ := exists_ne_zero_of_sum_ne_zero (sum.trans_ne one_ne_zero)
  have lift := lift_atom hu (atoms j) (box j)
  refine ⟨f j, lift, trace_of_hit root (A.balance _ lift.ker) (fun i ↦ box j (A.σ i))
    hp hr hit, ?_⟩
  refine ⟨by rw [mulVec_sub, hu.ker, lift.ker, sub_zero], ?_, ?_⟩
  · intro a ha
    have le := (box j a).2
    rw [max_eq_right (hu.pos a ha)] at le
    exact sub_nonneg.mpr le
  · intro a ha
    rw [Pi.sub_apply, hu.pins a ha, lift.pins a ha, sub_zero]

end Arm

end GroupOptimization.GeneralDeltaIP.Packing
