import GroupOptimization.CongruencySubmodular.Families

noncomputable section
namespace GroupOptimization.CongruencySubmodular

open GroupOptimization.Positive GroupSFM

/-- Lemma 2.1 (Isolation by membership requirements). For an inclusion-minimal
optimum of label r, at most h inclusions and h exclusions make it the least
ordinary minimizer. The transversal bound h must hold on every ground set. -/
theorem isolationByMembership :
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Finset V)) (_hL : RingFamily L)
    (f : Finset V → ℝ) (_hf : SubmodularOn L f) (labels : V → G) (r : G) (S : Finset V)
    (_opt : Minimal (Minimizes (fiber L labels r) f) S)
    (h : ℕ) (_bound : h ∈ transversalBounds G),
    ∃ P Q : Finset V, P ⊆ S ∧ Disjoint S Q ∧ P.card ≤ h ∧ Q.card ≤ h ∧
      Least (pin L P Q) f S := by
  intro G _ _ _ V _ _ L hL f hf g r S opt h bound
  obtain ⟨hs, hs'⟩ := Finset.mem_filter.mp opt.1.1
  have hopt : MinimalOpt L f g r S := by
    refine ⟨hs, hs', fun X hx hr ↦ ?_⟩
    have hx' : X ∈ fiber L g r := Finset.mem_filter.mpr ⟨hx, hr⟩
    exact ⟨opt.1.2 hx', fun hle ↦ opt.2 ⟨hx', fun _ hy ↦ hle.trans (opt.1.2 hy)⟩⟩
  obtain ⟨P, Q, hp, hq, hp', hq', hm, ht⟩ :=
    isolation (bound V).reward hL.closed hf hopt
  exact ⟨P, Q, hp, hq, hp', hq', ⟨hm.1, fun X ↦ hm.2 X⟩, fun X hx ↦ ht X hx.1 (hx.2 hm.1)⟩

end GroupOptimization.CongruencySubmodular
