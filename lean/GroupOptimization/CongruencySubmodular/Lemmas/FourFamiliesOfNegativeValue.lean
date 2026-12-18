module

public import GroupOptimization.CongruencySubmodular.Data.Monomials

/-!
# Appendix E. Monomial families that are strict sublevel sets
-/

@[expose] public section

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupSFM

/-- Lemma E.2 (Four families of negative value). If four subfamilies of the
monomial coordinates have negative value, at least one of the four indicated
meet and join combinations has negative value. -/
theorem fourFamiliesOfNegativeValue :
  ∀ {η : ℕ} (E : Finset (Finset (Fin η)))
    (f : Finset (Finset (Fin η)) → ℝ) (_hf : SubmodularOn E.powerset f)
    (Φ₁ Φ₂ Φ₃ Φ₄ : Finset (Finset (Fin η)))
    (_h₁ : Φ₁ ⊆ E) (_h₂ : Φ₂ ⊆ E) (_h₃ : Φ₃ ⊆ E) (_h₄ : Φ₄ ⊆ E)
    (_n₁ : f Φ₁ < 0) (_n₂ : f Φ₂ < 0) (_n₃ : f Φ₃ < 0) (_n₄ : f Φ₄ < 0),
    f ((Φ₁ ∩ Φ₂) ∩ (Φ₃ ∪ Φ₄)) < 0 ∨ f ((Φ₁ ∩ Φ₂) ∪ (Φ₃ ∪ Φ₄)) < 0 ∨
    f ((Φ₃ ∩ Φ₄) ∩ (Φ₁ ∪ Φ₂)) < 0 ∨ f ((Φ₃ ∩ Φ₄) ∪ (Φ₁ ∪ Φ₂)) < 0 := by
  intro η E f hf A B C D ha hb hc hd na nb nc nd
  have sub {X Y} (hx : X ⊆ E) (hy : Y ⊆ E) :=
    hf (Finset.mem_powerset.mpr hx) (Finset.mem_powerset.mpr hy)
  by_contra! bad
  obtain ⟨_, _, _, _⟩ := bad
  linarith [sub ha hb, sub hc hd,
    sub ((Finset.inter_subset_left (s₂ := B)).trans ha) (Finset.union_subset hc hd),
    sub ((Finset.inter_subset_left (s₂ := D)).trans hc) (Finset.union_subset ha hb)]

end GroupOptimization.CongruencySubmodular
