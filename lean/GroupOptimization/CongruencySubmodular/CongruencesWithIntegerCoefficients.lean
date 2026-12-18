import GroupOptimization.CongruencySubmodular.ResidueProgram

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine
open Congruences

/-- Corollary 5.1 (Several congruences with integer coefficients). For fixed positive
moduli, minimize f on the members whose tuple of sums belongs to Ω, or report
infeasibility. The deterministic strongly polynomial algorithm uses one Euclidean
division per integer coefficient and a value oracle as in Theorem 1.1. -/
theorem congruencesWithIntegerCoefficients {k : ℕ} (M : Moduli k)
    (e : Fin (Fintype.card (Residue M)) ≃ Residue M) :
    ∃ (p : Code) (c b : ℕ), ∀ (n : ℕ) (D : Description n) (f : Finset (Fin n) → ℚ),
      SubmodularOn D.family f → ∀ (ξ : Fin k → Fin n → ℤ) (Ω : Finset (Residue M)),
      let x := input M e D ξ Ω
      ∃ (u v : Cost) (z : Value) (X : Option (Finset (Fin n))),
        IExec reduce x u z ∧ Exec (D.oracle f) p z v (.selection X) ∧
        Selection (allowed M D ξ Ω) f X ∧
        -- Count the entire reduction, including the discarded quotient registers.
        let t := u.join v
        let s := 2 + n + D.arcs.length
        t.time ≤ s ^ c ∧ t.bits ≤ (s + max x.width t.seen) ^ b := by
  obtain ⟨p,c,b,h⟩ := Case.combined M e
  refine ⟨p,c,b,fun n D f hf ξ Ω ↦ ?_⟩
  let I : Case M := ⟨n,D,f,hf,ξ,Ω⟩
  obtain ⟨u,v,hu,hv,ht,hb⟩ := h I
  refine ⟨u,v,I.reduced e,I.selected e,hu,hv,I.valid e,?_,?_⟩
  · exact ht.trans (Nat.pow_le_pow_left
      (show n+D.arcs.length+2 ≤ 2+n+D.arcs.length by omega) _)
  · let w := max (I.src e).width (u.join v).seen
    exact hb.trans (Nat.pow_le_pow_left
      (show n+D.arcs.length+w+2 ≤ 2+n+D.arcs.length+w by omega) _)

end GroupOptimization.CongruencySubmodular
