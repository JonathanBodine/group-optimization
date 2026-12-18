module

public import Mathlib
public import Challenges.Model
public import Challenges.CongruencySubmodular.Families

/-!
# Appendix E. Monomial families that are strict sublevel sets
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM

/-- Lemma E.2 (Four families of negative value). If four subfamilies of the
monomials in E have negative value, at least one of the four indicated
meet and join combinations has negative value. -/
theorem fourFamiliesOfNegativeValue {η : ℕ} (E : Finset (Finset (Fin η)))
    (f : Finset (Finset (Fin η)) → ℝ) (hf : SubmodularOn E.powerset f)
    (Φ₁ Φ₂ Φ₃ Φ₄ : Finset (Finset (Fin η)))
    (h₁ : Φ₁ ⊆ E) (h₂ : Φ₂ ⊆ E) (h₃ : Φ₃ ⊆ E) (h₄ : Φ₄ ⊆ E)
    (n₁ : f Φ₁ < 0) (n₂ : f Φ₂ < 0) (n₃ : f Φ₃ < 0) (n₄ : f Φ₄ < 0) :
    f ((Φ₁ ∩ Φ₂) ∩ (Φ₃ ∪ Φ₄)) < 0 ∨ f ((Φ₁ ∩ Φ₂) ∪ (Φ₃ ∪ Φ₄)) < 0 ∨
    f ((Φ₃ ∩ Φ₄) ∩ (Φ₁ ∪ Φ₂)) < 0 ∨ f ((Φ₃ ∩ Φ₄) ∪ (Φ₁ ∪ Φ₂)) < 0 := by
  sorry

end GroupOptimization.CongruencySubmodular
