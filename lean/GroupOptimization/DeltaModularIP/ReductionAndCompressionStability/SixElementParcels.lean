import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.SixElementParcelsHelpers
import GroupOptimization.DeltaModularIP.Shared.Mark.SpineAndMarkOuter

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

private theorem sixElementParcels_aux_star (H : Graph E T) (simple : H.Simple)
    (t : Fin 3 → E) (inj : Injective t) (star : H.Star t) :
    ∃ a, Mark.Form ⟨H.tail, H.head⟩ true t a := by
  let G : Mark.Ends E T := ⟨H.tail, H.head⟩
  obtain ⟨v, hv⟩ := star
  have pick (i) : ∃ w, w ≠ v ∧ Mark.Meets G (t i) v w := by
    have hit := hv ▸ Set.mem_range_self (f := t) i
    rcases (show H.tail (t i) = v ∨ H.head (t i) = v from hit) with h | h
    · exact ⟨_, fun e ↦ simple.1 _ (h.trans e.symm), .inl ⟨h, rfl⟩⟩
    exact ⟨_, fun e ↦ simple.1 _ (e.trans h.symm), .inr ⟨rfl, h⟩⟩
  choose a ne meets using pick
  have eq (i) : s(H.tail (t i), H.head (t i)) = s(v, a i) := by
    rcases meets i with h | h
    · exact Sym2.eq_iff.mpr (.inl h)
    exact Sym2.eq_iff.mpr (.inr h)
  refine ⟨a, v, ?_, ne, meets, fun e h ↦ hv.symm ▸ h⟩
  intro i j same
  apply inj
  apply simple.2
  dsimp
  rw [eq, eq, same]

/-- Lemma B.12 (Six-element parcels). Sufficiently many disjoint selected
triangles satisfying the cut condition in a graphic space, or selected
degree-three stars in a simple cographic representation, give a minor
consisting of nₚ independent six-element parcels, with the targets retained. -/
theorem sixElementParcels (nₚ : ℕ) (hn : 1 ≤ nₚ) :
    ∃ n₀ : ℕ, ParcelThreshold nₚ n₀ := by
  obtain ⟨l, step⟩ := Mark.graphStep nₚ hn
  refine ⟨max 6 l, ?_⟩
  intro E T C _ _ _ H V t type large dis tri cuts
  let G : Mark.Ends E T := ⟨H.tail, H.head⟩
  have fr := sixElementParcels_aux_frame ((le_max_left _ _).trans large) dis
    (fun i _ hx ↦ Binary.Triangle.relation (tri i) hx) cuts
  obtain ⟨cog, eq, form⟩ : ∃ cog, V = Mark.model G cog ∧ ∀ i, ∃ a, Mark.Form G cog (t i) a := by
    rcases type with rfl | ⟨simple, rfl, star⟩
    · exact ⟨false, rfl, fun i ↦ Mark.cycle G _ (tri i)⟩
    exact ⟨true, rfl, fun i ↦ sixElementParcels_aux_star H simple _ (dis.1 i) (star i)⟩
  choose a ha using form
  subst V
  obtain ⟨τ, f, Q, b, inj, _, distinct, off, shape⟩ :=
    step G cog t a (by rw [← Nat.card_eq_fintype_card]; exact (le_max_right _ _).trans large)
      ⟨fr, ha, Mark.GraphReduction.lower Mark.boundaryRank G cog fr⟩
  refine ⟨⟨τ, inj⟩, ⟨_, distinct⟩, Q, b, fun _ _ ↦ rfl,
    Set.disjoint_left.mpr ?_, fun x ↦ ?_⟩
  · rintro _ h ⟨j, rfl⟩
    exact off j h
  change x ∈ Mark.panel _ Q (t ∘ τ) f ↔ _
  rw [shape]
  exact forall_congr' fun i ↦ sixElementParcels_aux_shape (b i) (fun j ↦ x (i, j))

end GroupOptimization.DeltaModularIP.Reduction
end
