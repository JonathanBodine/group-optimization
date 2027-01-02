import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.WedgesModuloImageHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

/-- Lemma I.19 (Variation identity). For the matrices of any graph obtained
by object deletion from H°, the two derivative wedges agree on ker Y.
In particular every link gives the identity twisted by its character value. -/
theorem variationIdentity [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G) :
    (∀ (K : Type) [Field K] [Algebra ℂ K] [Algebra H.𝔽 K] [IsScalarTower ℂ H.𝔽 K]
        (d : H.Variation ψ K),
      let P := overField K H.P
      let Q := overField K (H.Q ψ ω)
      Congruent (overField K (H.Y ψ ω))
        (wedge (P *ᵥ d.a₁) (P *ᵥ d.a₂)) (wedge (Q *ᵥ d.a₁') (Q *ᵥ d.a₂'))) ∧
    (∀ a : H.Link,
      let x := a.val.1
      let y := a.val.2
      let Q := H.Q ψ ω
      Congruent (H.Y ψ ω) (wedge (H.P.col x) (H.P.col y))
        (algebraMap ℂ H.𝔽 (ψ (H.linkLabel a)) • wedge (Q.col x) (Q.col y))) := by
  have main (K : Type) [Field K] [Algebra ℂ K] [Algebra H.𝔽 K] [IsScalarTower ℂ H.𝔽 K]
      (d : H.Variation ψ K) :
      let P := overField K H.P
      let Q := overField K (H.Q ψ ω)
      Congruent (overField K (H.Y ψ ω))
        (wedge (P *ᵥ d.a₁) (P *ᵥ d.a₂)) (wedge (Q *ᵥ d.a₁') (Q *ᵥ d.a₂')) := by
    intro P Q u v hu hv
    have sk := variationIdentity_aux_over (K := K) H ψ ω
    rw [← variationIdentity_aux_derive H ψ ω d,dotProduct_comm]
    exact variationIdentity_aux_kills sk hu _
      (Equality.derive_project d.D _ sk v (variationIdentity_aux_kills sk hv))
  refine ⟨main,?_⟩
  intro a x y Q
  obtain ⟨d,_,hd⟩ := variationIdentity_aux_link H a
  let c := algebraMap ℂ H.𝔽 (ψ (H.linkLabel a))
  let δ : H.Variation ψ H.𝔽 :=
    { D := d
      a₁ := Pi.single x 1
      a₂ := Pi.single y 1
      a₁' := c • (Pi.single x 1 : Node E R → H.𝔽)
      a₂' := Pi.single y 1
      trivial := by simpa [x,y,overField] using hd 1
      twisted := by simpa [c,x,y,overField] using hd ψ }
  have h := main H.𝔽 δ
  have scale (u v : R → H.𝔽) : wedge (c • u) v = c • wedge u v := by
    rw [wedge,wedge,smul_vecMulVec,vecMulVec_smul,smul_sub]
  simp [δ,overField,mulVec_smul,scale] at h
  exact h

end GroupOptimization.DeltaModularIP.Cut
end
