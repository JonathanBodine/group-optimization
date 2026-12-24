import TrimodularIP.BitCode.Job

/-!
# Computing a nonzero dependence on the prescribed rows
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Job

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable (I : Job)

/-- Extend the promised dependence by zeros onto the computed basis. -/
theorem kernel : ∃ H : Fin I.n → ℤ, (∃ j, ¬ I.p ∣ H j) ∧
    (∀ x, I.p ∣ H ⬝ᵥ (I.block *ᵥ x)) ∧ (∀ j, I.order j ∉ I.J → H j = 0) := by
  obtain ⟨μ,h⟩ := I.close
  refine ⟨μ ∘ I.order,?_,?_,fun j hj ↦ h.dependence.supported _ hj⟩
  · obtain ⟨i,hi⟩ := h.dependence.nonzero
    have hJ : i ∈ I.J := by
      by_contra hJ
      exact hi (by simp [h.dependence.supported i hJ])
    obtain ⟨j,rfl⟩ := I.covers hJ
    exact ⟨j,hi⟩
  intro x
  rw [h.dependence.restrict_dot I.injective I.covers (I.block *ᵥ x) (I.X.Q *ᵥ x) (fun _ _ ↦ rfl)]
  exact h.dependence.kills x

theorem magnitude : |I.block.det| = I.p := by
  obtain ⟨H,hn,hk,_⟩ := I.kernel
  exact dependence_det I.prime (I.minors I.order) I.nonzero hn hk

open Short.Basis

def table := residues I.block I.p

theorem entry : ∃ a i, I.table a i ≠ 0 := hasEntry I.prime I.magnitude

def localRow := row I.table I.p (pivotRow I.entry) (pivotCol I.entry)

theorem local_spec :
    I.localRow (pivotCol I.entry) = 1 ∧ (∀ j, 0 ≤ I.localRow j ∧ I.localRow j < I.p) ∧
      ∀ x, I.p ∣ I.localRow ⬝ᵥ (I.block *ᵥ x) :=
  row_spec I.prime I.magnitude (pick_spec (pick_spec I.entry))

/-- A position added to complete the basis is invisible modulo p.
The coordinate vector there is in the image over the integers, by
the index-p lattice characterization applied to the promised dependence. -/
theorem vanishes {j : Fin I.n} (hj : I.order j ∉ I.J) : I.localRow j = 0 := by
  obtain ⟨H,he,hk,hz⟩ := I.kernel
  let z := (Pi.single j 1 : Fin I.n → ℤ)
  have hd : I.p ∣ H ⬝ᵥ z := by simp [z,hz _ hj]
  obtain ⟨x,hx⟩ := (PrimeBasis.lattice I.prime I.magnitude he hk z).mpr hd
  have hp := I.local_spec.2.2 x
  rw [hx,show z = Pi.single j 1 from rfl,dotProduct_single,mul_one] at hp
  have hb := I.local_spec.2.1 j
  have := I.prime
  rcases this with h|h <;> rw [h] at hp hb <;> omega

end GroupOptimization.TrimodularIP.Nearby.Job
