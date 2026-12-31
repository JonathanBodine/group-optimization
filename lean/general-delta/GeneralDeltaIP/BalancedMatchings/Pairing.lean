import GeneralDeltaIP.BalancedMatchings.Graph

/-!
# Pairing equal vertex multiplicities

Testing with point indicators gives equipotent fibers, even if the
vertex type is infinite. The resulting bijection specifies which
first channel should follow each last channel.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Channels

open GainGraphs Finset
open scoped Classical

variable {C V A H : Type} [AddCommGroup H]

private theorem pairing {I : Type} [Fintype I] (f g : I → V)
    (bal : ∀ φ : V → ℤ, (∑ i, φ (f i)) = ∑ i, φ (g i)) :
    ∃ τ : I ≃ I, ∀ i, f i = g (τ i) := by
  have counts (v : V) : Fintype.card {i // f i = v} = Fintype.card {i // g i = v} := by
    have eq := bal (fun x ↦ if x = v then 1 else 0)
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [← sum_filter] using eq
  let e (v : V) := Fintype.equivOfCardEq (counts v)
  let τ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨τ, fun i ↦ (e (f i) ⟨i, rfl⟩).property.symm⟩

theorem Valid.pair {P : Channels C V A} {S : Finset A} (h : P.Valid S) :
    ∃ τ : S ≃ S, ∀ i : S, P.vertex (P.last i.val) = P.vertex (P.first (τ i).val) := by
  apply pairing (fun i : S ↦ P.vertex (P.last i.val)) (fun i : S ↦ P.vertex (P.first i.val))
  intro φ
  rw [sum_coe_sort S (fun a ↦ φ (P.vertex (P.last a))),
    sum_coe_sort S (fun a ↦ φ (P.vertex (P.first a)))]
  exact (h.2.2 φ).symm

/-- An indexed family of arcs with distinct tails and successor
permutation is a packing at the level of total gains. -/
theorem indexed {E I : Type} [Fintype I] [Fintype V] {D : GainMultidigraph V E H}
    (f : I → E) (τ : I ≃ I) (distinct : Function.Injective (D.tail ∘ f))
    (next : ∀ i, D.head (f i) = D.tail (f (τ i))) :
    ∃ Z : CyclePacking D, Z.totalGain = ∑ i, D.gain (f i) := by
  have inj : Function.Injective f := distinct.of_comp
  let S := univ.image f
  have tails : Set.InjOn D.tail S := by
    intro a ha b hb eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact congrArg f (distinct eq)
  have heads : Set.InjOn D.head S := by
    intro a ha b hb eq
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rw [next, next] at eq
    exact congrArg f (τ.injective (distinct eq))
  have same : S.image D.tail = S.image D.head := by
    unfold S
    rw [image_image, image_image]
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨τ.symm i, mem_univ _, by simp [next]⟩
    intro hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨τ i, mem_univ _, (next i).symm⟩
  obtain ⟨Z, gain⟩ := spectrum_of_balanced_arcs (D := D) S tails heads same
  exact ⟨Z, gain.trans (sum_image inj.injOn)⟩

end GroupOptimization.GeneralDeltaIP.Packing.Channels
