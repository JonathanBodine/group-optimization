import GeneralDeltaChallenges.Localization
import GeneralDeltaIP.Atoms.Results

/-!
# Decreasing the packing limit on a private region

A nonquiet region supports a conformal atom of nonzero value. Its
coordinates on original labels are binary. Reserve it to extend any
packing on a disjoint region by one member.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Localize

open Finset Matrix Gain

variable {N n e : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}

theorem extend_work {A : Finset (Fin n)} {u : Fin n → ℤ} (sub : A ⊆ R)
    (h : D.Work A u) : D.Work R u :=
  ⟨h.ker, fun a ha ↦ h.on a (fun h ↦ ha (sub h)), h.pos⟩

private theorem active_atom (busy : ¬ D.Quiet R) :
    ∃ u, D.Work R u ∧ Atom D.E u ∧ D.val u ≠ 0 := by
  unfold Arena.Quiet at busy
  push Not at busy
  obtain ⟨x, work, nz⟩ := busy
  obtain ⟨m, f, atoms, total, _, box⟩ := atomization _ D.tu x work.ker
  have add : ∑ j, D.val (f j) = D.val x := by
    have eq : (∑ j, f j ∘ D.π) = x ∘ D.π := by
      funext i
      rw [Finset.sum_apply]
      exact total _
    unfold Arena.val
    rw [← dotProduct_sum, eq]
  obtain ⟨j, _, value⟩ := exists_ne_zero_of_sum_ne_zero (add.trans_ne nz)
  refine ⟨f j, ⟨(atoms j).ker, ?_, ?_⟩, atoms j, value⟩
  · intro a ha
    have h := box j a
    rw [work.on a ha] at h
    omega
  · intro i
    exact le_trans (le_min le_rfl (work.pos i)) (box j _).1

theorem quiet_of_zero (cap : D.Cap R 0) : D.Quiet R := by
  by_contra busy
  obtain ⟨u, work, atom, value⟩ := active_atom busy
  have le := cap 1 (fun _ ↦ u) (fun _ ↦ ⟨work, value⟩) (fun i ↦ by
    simpa using (abs_le.mp (atom.unit (D.π i))).2)
  omega

theorem private_capacity {k : ℕ} (cap : D.Cap R (k + 1)) {A C : Finset (Fin n)}
    (apart : Disjoint A C) (busy : ¬ D.Quiet (R ∩ C)) : D.Cap (R ∩ A) k := by
  obtain ⟨u, work, atom, value⟩ := active_atom busy
  intro m f hf load
  apply Nat.le_of_succ_le_succ
  apply cap (m + 1) (Fin.cons u f)
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨extend_work inter_subset_left work, value⟩
    | succ j => exact ⟨extend_work inter_subset_left (hf j).1, (hf j).2⟩
  · intro i
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    by_cases ha : D.π i ∈ A
    · have out : D.π i ∉ R ∩ C := fun h ↦ disjoint_left.mp apart ha (mem_inter.mp h).2
      rw [work.on _ out, zero_add]
      exact load i
    · have out : D.π i ∉ R ∩ A := fun h ↦ ha (mem_inter.mp h).2
      rw [sum_eq_zero (fun j _ ↦ (hf j).1.on _ out), add_zero]
      exact (abs_le.mp (atom.unit _)).2

end GroupOptimization.GeneralDeltaIP.Packing.Localize
