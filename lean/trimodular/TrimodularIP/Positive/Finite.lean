import TrimodularIP.Positive.ProjectedBounds

/-!
# From the finite obstruction to all anchor clauses of §10
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

variable {S : Set ι} {J A : Finset ι}

variable [Fintype ι] [Fintype κ] {I : Finset ι} {q : Fin n → ℤ} {m : κ → ℤ}

variable {s : ℕ} {P : Matrix (Fin n) (Fin s) ℤ} {u : Fin s → S}

variable {D' : Matrix ι (Fin s) ℤ} {F' : Matrix κ (Fin s) ℝ} {γ' : Fin s → ℤ}
  {p k l : ι} {U : Finset ι} {hc : Projection.LocalData D' F' γ' I}


/-- Lemma 6.11, using the projections of §5 verbatim. -/
def FiniteObstruction : Prop :=
  ∃ m : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
    {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
    (h : Projection.LocalData D F γ I), Projection.Excludes D F γ →
    ∀ U ⊆ I, (∀ p ∈ U, Projection.Hit h {p}) →
    (∀ p ∈ U, ∀ k ∈ U, p ≠ k → ¬Projection.Hit h {p,k}) →
    (∀ p ∈ U, ∀ k ∈ U, ∀ l ∈ U, p ≠ k → p ≠ l → k ≠ l →
      ¬Projection.Covered h {p,k,l}) → U.card ≤ m

theorem anchors_of_finite (hf : FiniteObstruction) : Anchors := by
  constructor
  · intro ι κ _ _ n D F γ j S I h p hp y ho hy
    obtain ⟨_,_,_,_,hc,_,c⟩ := h.project ⟨p,hp⟩
    simpa [sumAt] using c.hit_le (c.hit h hc hp) ho hy
  · intro ι κ _ _ n D F γ j S I h p hp k hk hne hn
    obtain ⟨_,_,_,_,hc,hex,c⟩ := h.project ⟨p,hp⟩
    have ha : Projection.Anchors hc p k :=
      ⟨hp,hk,fun e ↦ hn (c.link e hne),fun _ ↦ c.hit h hc hp⟩
    exact ⟨(c.proj _).mp ha.feasible,c.projected (ha.projected hex)⟩
  · intro ι κ _ _ n D F γ j S I h p hp k hk hne hn y ho hy
    obtain ⟨_,_,_,_,hc,hex,c⟩ := h.project ⟨p,hp⟩
    have ha : Projection.Anchors hc p k :=
      ⟨hp,hk,fun e ↦ hn (c.link e hne),fun _ ↦ c.hit h hc hp⟩
    simpa [sumAt,hne] using c.cover_le (ha.cover hex) ho hy
  obtain ⟨m,hm⟩ := hf
  refine ⟨m,?_⟩
  intro ι κ _ _ n D F γ j S I h hsize
  obtain ⟨_,_,_,_,hc,hex,c⟩ := h.project (card_pos.mp (by omega))
  by_contra! he
  apply hsize.not_ge
  apply hm hc hex I (Subset.refl _) (fun p hp ↦ c.hit h hc hp)
  · exact fun p hp k hk hne hh ↦ he.1 p hp k hk hne (c.link hh hne)
  exact fun p hp k hk l hl h₁ h₂ h₃ hh ↦
    he.2 p hp k hk l hl h₁ h₂ h₃ (c.joint hh h₁ h₂ h₃)

end GroupOptimization.TrimodularIP.Positive

namespace GroupOptimization.TrimodularIP
open _root_.GroupOptimization.TrimodularIP.Positive

theorem positiveGains_of_finite (hI : IntegralDecompositions) (hs : SiteFacts)
    (hf : FiniteObstruction) : PositiveGains :=
  positiveGains hI hs (anchors_of_finite hf)

theorem mass_of_integral_finite (hI : IntegralDecompositions) (hs : SiteFacts)
    (hf : FiniteObstruction) : WeightOfChargedCircuits :=
  mass_of_integral_positive hI (positiveGains_of_finite hI hs hf)

end GroupOptimization.TrimodularIP
