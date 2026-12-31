import GeneralDeltaIP.CliqueExternal.Basic

/-! # Terminal scores and ordinary exterior contacts -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Function Finset
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

namespace ExternalRead

omit [Fintype E] in
theorem visible_price (vis : Visible X t f g R Y) {y : Bits E} (hy : y ∈ X)
    (p : Bits M) (u : Bits (Fin k)) :
    f y ⬝ᵥ p + g y ⬝ᵥ u = R.indicator (f y) ⬝ᵥ p + price (hub Y f g y) p u := by
  have sum : (fun z : Y ↦ f y z.val) ⬝ᵥ (fun z ↦ p z.val) =
      Y.indicator (f y) ⬝ᵥ p := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro j out
      rw [Set.indicator_of_notMem (show j ∉ Y from fun hj ↦ out ⟨⟨j,hj⟩,rfl⟩),zero_mul]
    intro j
    rw [Set.indicator_of_mem j.property]
  have parts : f y = R.indicator (f y) + Y.indicator (f y) := by
    funext j
    by_cases hj : j ∈ R
    · simp [hj,Set.disjoint_left.mp vis.apart hj]
    by_cases h : j ∈ Y
    · simp [hj,h]
    have off : f y j = 0 := by_contra fun nz ↦ h ((vis.live _ hy nz).resolve_left hj)
    simp [hj,h,off]
  unfold price hub
  rw [← add_assoc,sum]
  conv_lhs => lhs; rw [parts,add_dotProduct]

omit [Fintype E] in
theorem price_add (a b : Hub Y k) (p : Bits M) (u : Bits (Fin k)) :
    price (a+b) p u = price a p u + price b p u := by
  simp only [price,Prod.fst_add,Prod.snd_add,add_dotProduct]
  ac_rfl

/-- Interior coordinates, hubs and ordinary terminal representatives are fixed. -/
def fixed (r₀ : Poles S F m → M) (D : Set M) : Set M :=
  Y ∪ D ∪ {v | ∃ j, ∀ p u, scores r₀ p u j = p v}

def Good (r₀ : Poles S F m → M) (D : Set M) (a : Poles S F m ⊕ M) : Prop :=
  ∀ v, a = .inr v → v ∉ fixed r₀ D

omit [Fintype E] in
theorem terminal (j : Poles S F m) : Good r₀ D (.inl j) := by
  intro _ eq
  cases eq

omit [Fintype E] in
theorem ordinary (vis : Visible X t f g R Y) (lay : Layout X t f g R Y D I S F j₀ r₀ L₀)
    {i : E} (out : i ∉ I) {v : M} (hv : v ∈ sees X t f R i) :
    ∃ a, Good r₀ D a ∧ ∀ p u, Sum.elim (scores r₀ p u) p a = p v := by
  by_cases rep : ∃ j, ∀ p u, scores r₀ p u j = p v
  · obtain ⟨j,hj⟩ := rep
    exact ⟨.inl j,terminal j,hj⟩
  refine ⟨.inr v,?_,fun _ _ ↦ rfl⟩
  rintro w eq
  obtain rfl := Sum.inr.inj eq
  rintro ((hy | hd) | ex)
  · exact Set.disjoint_left.mp vis.apart hv.2 hy
  · let s : S := ⟨_,lay.border _ out v hv hd⟩
    have eqv : v = r₀ (.inl s) := Sum.inl.inj (lay.boundary s)
    exact rep ⟨.inl s,fun p _ ↦ congrArg p eqv.symm⟩
  exact rep ex

end ExternalRead

end GroupOptimization.GeneralDeltaIP.Clique
