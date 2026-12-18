module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Appendix D. Minimization over a restricted ring family
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM GroupSFM.Machine

/-- Lemma D.1 (Minimization over L[P,Q]). In strongly polynomial time return
a minimizer and its value, or report an empty restriction. The oracle accepts
only members of L[P,Q], even though f is submodular on all of L. -/
theorem minimizationOverRestriction :
    ∃ (p : Code) (c b : ℕ), ∀ (n : ℕ) (D : Description n) (f : Finset (Fin n) → ℚ),
      SubmodularOn D.family f → ∀ P Q : Finset (Fin n),
        let L := pin D.family P Q
        let oracle : Oracle := ⟨n, fun X ↦ X ∈ L, f⟩
        -- Encode the size by n+1 so a singleton reply is possible also when n = 0.
        let x := Value.pair (.idx (n + 1)) (.pair D.input (.pair (.mask P) (.mask Q)))
        ∃ (t : Cost) (a : Reply (Fin n) ℚ),
          Exec oracle p x t (.minimumReply a) ∧ Answer L f a ∧
          -- The masks use n bits each. No input field holds a rational register.
          let s := 2 + n + D.arcs.length
          t.time ≤ s ^ c ∧ t.bits ≤ (s + t.seen) ^ b := by
  sorry

end GroupOptimization.CongruencySubmodular
