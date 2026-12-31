import GeneralDeltaIP.Atoms.Results
import GeneralDeltaIP.CircuitGain.Expansion
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.ThinTransport.Results

/-! # Small supports in a matrix display

A conformal circuit through an active coordinate of an atom has to
be the whole atom. On a row basis of the matrix, the adapted basis
lemma then covers all but one coordinate of the atom.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixTables

open Finset Matrix Gain Circuits TrimodularIP.Sites TrimodularIP.Representatives
open TrimodularIP.Toolkit (null_iff)

variable {a r : ℕ} {A : Matrix (Fin r) (Fin a) ℤ} {x : Fin a → ℤ}

private theorem circuit (tu : A.IsTotallyUnimodular) (atom : Atom A x) :
    Circuit (null A) x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp atom.nz
  obtain ⟨q, hq, hc, _⟩ := conformalAt (UnitSpace.of_null tu).stable
    (null_iff.mpr atom.ker) (i := i) (by simpa using hi)
  have aq := atom_of_circuit tu hq
  have eq : q = x := by
    refine (atom.indiv q aq.ker ?_).resolve_left aq.nz
    intro j
    have := conformal_circuit_bounds tu hq hc j
    have := abs_le.mp (atom.unit j)
    omega
  exact eq ▸ hq

theorem size (tu : A.IsTotallyUnimodular) (rank : (overQ A).rank ≤ 5)
    (atom : Atom A x) : (univ.filter (fun j ↦ x j ≠ 0)).card ≤ 6 := by
  obtain ⟨k, f, basis⟩ := Cap.exists_presentation_submatrix A
  let U := A.submatrix f id
  have hk : k ≤ 5 := by
    rw [← basis.dim, Cap.rowSpace, ← rank_eq_finrank_span_row]
    exact rank
  have he : null U = null A := by
    refine Submodule.ext fun y ↦ ?_
    change realMatrix U *ᵥ y = 0 ↔ realMatrix A *ᵥ y = 0
    exact ⟨real_kernel_mono basis.2.ge, real_kernel_mono basis.2.le⟩
  have hc : Circuit (null U) x := by rw [he]; exact circuit tu atom
  obtain ⟨K, j, _, _, cover⟩ := GroupConstrainedIP.RowBound.adapted_support
    (CircuitGain.full basis.1) (CircuitGain.kernel_circuit hc)
  have sub : univ.filter (fun i ↦ x i ≠ 0) ⊆ insert j (univ.image K) := by
    intro i hi
    by_cases eq : i = j
    · simp [eq]
    obtain ⟨l, rfl⟩ := cover i (mem_filter.mp hi).2 eq
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  have le : (univ.image K).card ≤ k := by simpa using (card_image_le (f := K) (s := univ))
  omega

end GroupOptimization.GeneralDeltaIP.Packing.MatrixTables
