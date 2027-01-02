import TrimodularIP.BitCode.Interface
import TrimodularIP.Timing.ResiduesCode
import TrimodularIP.Reduction.Rank

/-!
# Extending a promised independent set by Paper II's greedy routine
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical



/-- The promises in part (a) are erased from the runtime input.
The objective comparison and distance proofs make no use of a supplied μ. -/
structure Job where
  K : ℕ
  m : ℕ
  n : ℕ
  X : UnitBox (Fin m) n
  w : Vec ℤ n
  t : ℤ
  u : Point n
  s : Query m
  J : Finset (Fin m)
  p : ℤ
  full : Full X.Q
  minors : ∀ f : Fin n → Fin m, |(X.Q.submatrix f id).det| ≤ 3
  slack : liftQ s = X.slack u
  close : ∃ μ, X.CloseRows u K J p μ

namespace Job
variable (I : Job)

def src := rowsInput I.X I.w I.t I.s I.J I.p

def ok := answer I.X I.w I.t I.u

theorem prime : I.p = 2 ∨ I.p = 3 := I.close.choose_spec.prime

theorem rank : (overQ I.X.Q).rank = I.n := Short.rank_of_full I.full

theorem indep : LinearIndepOn ℚ (overQ I.X.Q) (I.J : Set (Fin I.m)) := by
  let e := I.J.equivFin.symm
  let A := I.X.Q.submatrix (fun i ↦ (e i).val) id
  have hI : LinearIndependent ℝ (fun j : I.J ↦ realMat I.X.Q j.val) :=
    I.close.choose_spec.independent
  have hf : Full Aᵀ := hI.comp e e.injective
  change LinearIndependent ℚ (fun j : I.J ↦ overQ I.X.Q j.val)
  rw [← linearIndependent_equiv e]
  exact (Distance.integer_independent ℚ Aᵀ).mpr hf

/-- The built-in greedy order processes J before unmarked rows. -/
def order := Greedy.order (overQ I.X.Q) I.J I.rank

theorem injective : Function.Injective I.order :=
  (Greedy.order_spec (overQ I.X.Q) I.J I.rank).2.injective.of_comp

theorem covers : (I.J : Set (Fin I.m)) ⊆ Set.range I.order := by
  let A := overQ I.X.Q
  let S := Greedy.basis A I.J
  have h := Greedy.basis_spec A I.J
  rw [order,(Greedy.order_spec _ _ I.rank).1]
  intro i hi
  refine (Greedy.extend_spec A I.J).1 ?_
  by_contra hn
  have hsub : (S : Set (Fin I.m)) ⊆ (I.J : Set (Fin I.m)) \ {i} := by
    intro j hj
    exact ⟨h.1 hj,fun he ↦ hn ((show j = i from he) ▸ hj)⟩
  apply I.indep.notMem_span (i := i) hi
  apply Submodule.span_mono (Set.image_mono hsub)
  change A i ∈ Greedy.span A S
  rw [show S = Greedy.basis A I.J from rfl,h.2.2]
  exact Greedy.subset_span A hi

def block := I.X.Q.submatrix I.order id

theorem nonzero : I.block.det ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℚ),Lattice.Inverse.detCast,← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  exact (Greedy.order_spec _ _ I.rank).2

end Job

end GroupOptimization.TrimodularIP.Nearby
