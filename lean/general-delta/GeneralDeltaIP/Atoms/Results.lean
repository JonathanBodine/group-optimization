import GeneralDeltaChallenges.Atoms
import GeneralDeltaIP.CircuitStep.Results

/-!
# Peeling conformal atoms from an integral kernel vector

A conformal circuit through any nonzero coordinate fits in the signed
box by total unimodularity. Every removal strictly decreases the sum
of the absolute coordinates and gives exact additivity coordinatewise.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Circuits TrimodularIP.Sites TrimodularIP.Representatives
open TrimodularIP.Toolkit (null_iff)

variable {n e : ℕ} {E : Matrix (Fin e) (Fin n) ℤ} {u q : Fin n → ℤ}

/-- Minimal support rules out any proper nonzero coordinate restriction. -/
theorem atom_of_circuit (tu : E.IsTotallyUnimodular) (hq : Circuit (null E) q) :
    Atom E q := by
  refine ⟨null_iff.mp hq.elementary.mem, fun he ↦ hq.elementary.ne (by simp [he]),
    (UnitSpace.of_null tu).unit _ hq, ?_⟩
  intro v ker keep
  by_cases nz : v = 0
  · exact Or.inl nz
  have sub : Function.support (realVec v) ⊆ Function.support (realVec q) := by
    simp only [support_realVec]
    intro i hi
    exact fun h ↦ hi (((keep i).resolve_left hi).trans h)
  have eq := hq.elementary.minimal _ (null_iff.mpr ker) (by simpa using nz) sub
  simp only [support_realVec] at eq
  right
  funext i
  rcases keep i with h | h
  · by_contra ne
    have hi : i ∈ Function.support q := fun hx ↦ ne (h.trans hx.symm)
    exact (show i ∈ Function.support v by rwa [eq]) h
  exact h

private theorem peel (tu : E.IsTotallyUnimodular) (ker : E *ᵥ u = 0) (nz : u ≠ 0) :
    ∃ q, Atom E q ∧ ∀ a, min 0 (u a) ≤ q a ∧ q a ≤ max 0 (u a) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  obtain ⟨q, hq, hc, _⟩ := conformalAt (UnitSpace.of_null tu).stable
    (null_iff.mpr ker) (i := i) (by simpa using hi)
  exact ⟨q, atom_of_circuit tu hq, conformal_circuit_bounds tu hq hc⟩

theorem atomization : Atomization := by
  intro n e E tu u ker
  induction hn : (∑ a, (u a).natAbs) using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    by_cases nz : u = 0
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp [nz], by simp [nz], fun i ↦ i.elim0⟩
    obtain ⟨q, atom, fit⟩ := peel tu ker nz
    have abs_sum (a) : |q a| + |(u - q) a| = |u a| := by
      have := fit a
      simp only [Pi.sub_apply, abs_eq_max_neg]
      omega
    have smaller : (∑ a, ((u - q) a).natAbs) < d := by
      rw [← hn]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp atom.nz
      refine sum_lt_sum (fun a _ ↦ ?_) ⟨i, mem_univ _, ?_⟩
      · have h := abs_sum a
        simp only [← Int.natCast_natAbs] at h
        omega
      · have h := abs_sum i
        simp only [← Int.natCast_natAbs] at h
        have := Int.natAbs_pos.mpr hi
        omega
    have rem : E *ᵥ (u - q) = 0 := by rw [mulVec_sub, ker, atom.ker, sub_zero]
    obtain ⟨m, f, atoms, total, mass, box⟩ := ih _ smaller (u - q) rem rfl
    refine ⟨m + 1, Fin.cons q f, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using atom
      | succ i => simpa using atoms i
    · intro a
      simp [Fin.sum_univ_succ, total]
    · intro a
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mass] using abs_sum a
    · intro i a
      cases i using Fin.cases with
      | zero => simpa using fit a
      | succ i =>
        have hb := box i a
        have := fit a
        rw [Pi.sub_apply] at hb
        simp only [Fin.cons_succ]
        omega

end GroupOptimization.GeneralDeltaIP.Gain
