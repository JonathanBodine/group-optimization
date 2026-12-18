import GroupOptimization.CongruencySubmodular.Lemmas.PolynomialTestForTransversal
import GroupOptimization.CongruencySubmodular.Lemmas.MinimizationByEnumeration
import GroupOptimization.Local.SharpLocal

/-!
# Proposition 4.1. Exact bound for prime-power order
-/

noncomputable section
namespace GroupOptimization

namespace CongruencySubmodular

open GroupOptimization.Positive GroupSFM
open scoped Classical

open Local.Prime in
/-- Apply the polynomial test on the minimal positive sets. This is common to
the group-algebra argument in Section 4 and the d-chain version in Appendix C. -/
theorem transversalOfBudget {G V : Type} [AddCommGroup G] [DecidableEq V] [Fintype V]
    {p d n : ℕ} [Fact p.Prime] {H : Filtration p G n} {L : Finset (Finset V)}
    {F : Finset V → ℝ} {b : Finset V → G} (hb : Budget H L d b)
    (hL : RingFamily L) (h0 : ∅ ∈ L) (hs : Supermodular L F) (hz : F ∅ = 0)
    (he : b ∅ = 0) (hp : ∀ X ∈ L, 0 < F X → b X ≠ 0) :
    ∃ P : Finset V, P.card ≤ d * n ∧ Meets L F P := by
  obtain ⟨Ψ, deg, eval⟩ := hb (k := 0) (Q := 1) (by simp)
  let R := L.filter (Transversals.MinimalPositive L F)
  have members (X) (hx : X ∈ R) : X.Nonempty := by
    have pos := (Finset.mem_filter.mp hx).2.1.2
    exact Finset.nonempty_iff_ne_empty.mpr fun h ↦ pos.ne (h ▸ hz.symm)
  have empty : MvPolynomial.eval (absence ∅) Ψ = 1 := by
    rw [show absence ∅ = (Local.absent ∅ : V → ZMod p) from rfl, eval ∅ h0]
    simp only [one_mul, he, atZero_basis, ite_true]
  have zero (A) (ha : A ⊆ R) (hn : A.Nonempty) :
      MvPolynomial.eval (absence (A.biUnion id)) Ψ = 0 := by
    obtain ⟨mem,_,pos⟩ := unionsOfMinimalPositiveSets V L hL h0 F hs hz A
      (fun _ hx ↦ (Finset.mem_filter.mp (ha hx)).2)
    obtain ⟨X,hx⟩ := hn
    have h := pos ((members X (ha hx)).mono (subset_cover hx))
    rw [show absence (A.biUnion id) = (Local.absent _ : V → ZMod p) from rfl, eval _ mem]
    simp [atZero_basis, hp _ mem h]
  obtain ⟨P,size,hit⟩ := polynomialTestForTransversal V (ZMod p) R members Ψ empty zero
  refine ⟨P, size.trans deg, fun X hx pos ↦ ?_⟩
  obtain ⟨Y,sub,h⟩ := exists_minimal_positive hx pos
  refine (hit Y (Finset.mem_filter.mpr ⟨h.1, ⟨h.1,h.2.1⟩, ?_⟩)).mono
    (Finset.inter_subset_inter sub Finset.Subset.rfl)
  exact fun Z hZ lo ↦ by_contra fun hn ↦ hZ.2.not_ge (h.2.2 Z hZ.1 ⟨lo,hn⟩)

/-- Proposition 4.1, transversal part. The least universal transversal bound for
the direct sum of cyclic groups of orders ℓ ^ μ i. -/
theorem primePowerTransversal (ℓ : ℕ) [Fact ℓ.Prime] {ι : Type} [Fintype ι] (μ : ι → ℕ) :
    IsLeast (transversalBounds (∀ i, ZMod (ℓ ^ μ i))) (∑ i, (ℓ ^ μ i - 1)) := by
  classical
  refine ⟨?_, fun _ hb ↦ Local.Prime.copies_lower ℓ μ (hb _).reward⟩
  intro V _ _ L F g hL h0 hs hz hv
  have budget : Local.Prime.Budget (Local.Prime.cyclicFiltration ℓ μ) L 1
      (fun X ↦ ∑ v ∈ X, g v) := by
    apply Local.Prime.Budget.modular hL.closed h0 le_rfl
    simpa using Local.offset_modular L 0 g
  simpa only [one_mul, Local.Prime.weight] using transversalOfBudget budget hL h0 hs hz
    (by simp) (fun X hx pos he ↦ pos.not_ge (hv X hx he))

/-- Section 4, after Proposition 4.1. For every target, Enum(h) lists every
inclusion-minimal optimum. This includes the cardinality congruences in Table 1
by taking coordinate i of each label to be the indicator of membership in Vᵢ. -/
def EnumerationDepth (G : Type) [AddCommGroup G] [DecidableEq G] (h : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : Finset (Finset V)), RingFamily L →
    ∀ f : Finset V → ℚ, SubmodularOn L f →
    ∀ (labels : V → G) (r : G) (S : Finset V),
      Minimal (Minimizes (fiber L labels r) f) S → Listed h L f S

/-- Proposition 4.1 (Exact bound for prime-power order) and the depth assertion
following its proof. The least universal transversal bound and the exact ordinary
enumeration depth are both ∑ i, (ℓ ^ μ i − 1). The lower example has that many
vertices, with each standard generator repeated one less than its order. -/
theorem primePower (ℓ : ℕ) [Fact ℓ.Prime] {ι : Type} [Fintype ι] (μ : ι → ℕ) :
    let G := ∀ i, ZMod (ℓ ^ μ i)
    let h := ∑ i, (ℓ ^ μ i - 1)
    -- The vertices in block i are the copies of generator i.
    let V := Σ i, Fin (ℓ ^ μ i - 1)
    let labels : V → G := fun v ↦ Pi.single v.1 1
    IsLeast (transversalBounds G) h ∧ EnumerationDepth G h ∧ CardinalityExample labels h := by
  refine ⟨primePowerTransversal ℓ μ, ?_⟩
  constructor
  · intro V _ _ L hL f hf labels r S opt
    let F := fun X ↦ (f X : ℝ)
    have sm : SubmodularOn L F := by
      intro X Y hx hy
      unfold F
      exact_mod_cast hf hx hy
    have cast_min (A : Finset (Finset V)) : Minimizes A F = Minimizes A f := by
      funext X
      exact propext (by simp [Minimizes, IsMinOn, IsMinFilter, Filter.eventually_principal, F])
    obtain ⟨P,Q,hp,hq,cp,cq,least⟩ := isolationByMembership _ V L hL F sm labels r S
      (by rwa [cast_min]) _ (primePowerTransversal ℓ μ).1
    exact ⟨P,Q,hq.mono_left hp,cp,cq,by unfold Least at least; rwa [cast_min] at least⟩
  · let V := Local.Prime.Copies ℓ μ
    let labels := Local.Prime.copiesLabel ℓ μ
    have zero : fiber Finset.univ labels 0 = {∅} := by
      ext X
      rw [Finset.mem_singleton, fiber, Finset.mem_filter]
      exact ⟨fun h ↦ by_contra fun hx ↦ Local.Prime.copies_nonzero ℓ μ
        (Finset.nonempty_iff_ne_empty.mpr hx) h.2, by rintro rfl; simp⟩
    refine ⟨Local.Prime.copies_card ℓ μ, zero, Local.Prime.loss_submodular, by simp, ?_, ?_, ?_, ?_⟩
    · intro P
      constructor
      · exact fun hit ↦ Finset.eq_univ_of_card P (le_antisymm (Finset.card_le_univ _)
          (Local.Prime.hits_all P hit))
      · rintro rfl X _ hx
        simpa using Finset.card_pos.mp (show 0 < X.card by simpa using hx)
    · intro X Y _ _
      have eq := Finset.card_union_add_card_inter X Y
      have q : ((X ∪ Y).card : ℚ) + (X ∩ Y).card = X.card + (Y.card : ℚ) := by
        exact_mod_cast eq
      linarith
    · intro X
      change Minimizes (fiber Finset.univ labels 0) _ X ↔ _
      rw [zero]
      exact ⟨fun h ↦ Finset.mem_singleton.mp h.1, by
        rintro rfl
        exact ⟨by simp, fun Y hy ↦ by simp [Finset.mem_singleton.mp hy]⟩⟩
    · rintro k hk ⟨P,Q,_,_,hq,hl⟩
      have ha : AttainsMinimum (pin Finset.univ P Q) (-Local.Prime.gain) ∅ := by
        refine ⟨hl.1.1,fun X hx ↦ ?_⟩
        have le : -(Finset.card (∅ : Finset V) : ℚ) ≤ -(X.card : ℚ) := hl.1.2 hx
        simp [V] at le
        simpa [Local.Prime.gain] using le
      exact hk.not_ge ((Local.Prime.copies_card ℓ μ).symm.le.trans
        ((Local.Prime.excludes_all P Q ha).trans hq))

end CongruencySubmodular

end GroupOptimization
