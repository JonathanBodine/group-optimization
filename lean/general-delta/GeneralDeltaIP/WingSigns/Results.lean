import GeneralDeltaIP.WingSigns.Circuit

/-! # Column signs and the trivial TU component for wings -/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Circuits Matrix Finset Gain

variable {N h r : ℕ} {I : Type} {M : Matrix (Fin h) (Fin N) ℤ}
  {P : Matrix (Fin r) (Fin N) ℤ}

/-- Reorienting columns preserves the owner, sites, polarities and links. -/
theorem Wings.signed (D : Wings I M P) (σ : Fin N → ℤ) (hs : ∀ i, |σ i| = 1) :
    ∃ E : Wings I (signedCols M σ) (signedCols P σ), E.links = D.links := by
  refine ⟨⟨D.owner, D.sites, D.polarity, D.links, SignedCopies.orient_tu D.tu hs,
    ?_, D.arity, D.signs, ?_⟩, rfl⟩
  · intro x hx b
    have eq : σ * portion D.owner b x = portion D.owner b (σ * x) := by
      funext i
      simp [portion, mul_ite]
    refine (SignedCopies.orient_mul M σ _).trans ?_
    change M *ᵥ (σ * portion D.owner b x) = 0
    rw [eq]
    exact D.privateRows _ ((SignedCopies.orient_mul M σ x).symm.trans hx) b
  intro b z circ part
  have own : Part D.owner b (σ * z) := fun i hi ↦ by simp [part i hi]
  have eq : signedCols P σ *ᵥ z = P *ᵥ (σ * z) := SignedCopies.orient_mul P σ z
  rw [eq]
  exact D.exports b _ (unsign_circuit hs circ) own

/-- A single TU block needs no export coordinates or links. -/
theorem trivialWings {N h : ℕ} (M : Matrix (Fin h) (Fin N) ℤ)
    (tu : M.IsTotallyUnimodular) (s : ℕ) :
    ∃ D : Wings Unit M (0 : Matrix (Fin 0) (Fin N) ℤ), (lift D.links).Pack univ s := by
  refine ⟨⟨fun _ ↦ (), fun _ ↦ ∅, fun _ ↦ 0, ∅, tu, ?_, by simp, ?_, ?_⟩, ?_⟩
  · intro x hx b
    have eq : portion (fun _ ↦ ()) b x = x := by ext; simp [portion]
    rwa [eq]
  · exact fun _ v ↦ v.elim0
  · intro _ _ _ _
    refine ⟨fun v ↦ v.elim0, ?_, ?_⟩ <;> simp [Allowed, mass]
  intro A valid _
  have empty : A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro X hX
    obtain ⟨_, v, _⟩ := (valid X hX).2.2
    exact v.1.elim0
  simp [empty]

end GroupOptimization.GeneralDeltaIP.Flow
