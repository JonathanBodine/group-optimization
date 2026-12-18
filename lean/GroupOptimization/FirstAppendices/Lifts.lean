module

public import GroupOptimization.Positive.Basic
public import GroupOptimization.CongruencySubmodular.Lemmas.FourFamiliesOfNegativeValue

/-!
# Monomial lifts and strict sublevel sets

Paper I, Appendix E. A bit vector on E is a subset of E. Functions
are defined on the ambient finite sets, with the submodular
inequality and sign condition restricted to subsets of E.
-/

@[expose] public section

namespace GroupOptimization.Monomial

open Finset

variable {V U : Type*} [DecidableEq V] [DecidableEq U]
  {E : Finset (Finset V)}

def RepresentsOnSubsets (E : Finset (Finset V)) (f : Finset (Finset V) → ℝ) : Prop :=
  (∀ A ⊆ E, ∀ B ⊆ E, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) ∧
  ∀ A ⊆ E, f A < 0 ↔ InMonomialFamily E A

def Realizable (E : Finset (Finset V)) : Prop := ∃ f, RepresentsOnSubsets E f

theorem with_bits (E : Finset (Finset V)) (U : Type*) [DecidableEq U] [Fintype U] :
    (∃ h : Finset (Finset V) → Finset U → ℝ, Projects E h) ↔ Realizable E := by
  constructor
  · rintro ⟨h,hs,hh⟩
    have hm (A) : ∃ C, ∀ D, h A C ≤ h A D := by
      obtain ⟨C,_,hc⟩ := univ.exists_min_image (h A) univ_nonempty
      exact ⟨C,fun D ↦ hc D (mem_univ _)⟩
    choose y hy using hm
    refine ⟨fun A ↦ h A (y A),fun A ha B hb ↦ ?_,fun A ha ↦ ?_⟩
    · exact (add_le_add (hy _ _) (hy _ _)).trans (hs A ha B hb (y A) (y B))
    · rw [← hh A ha]
      exact ⟨fun h ↦ ⟨_,h⟩,fun ⟨D,hD⟩ ↦ (hy A D).trans_lt hD⟩
  · rintro ⟨f,hf,he⟩
    refine ⟨fun A _ ↦ f A,fun A ha B hb _ _ ↦ hf A ha B hb,fun A ha ↦ ?_⟩
    simp [he A ha]

theorem lift_sub (E : Finset (Finset V)) (X : Finset V) : Φ E X ⊆ E :=
  filter_subset _ _

/-- Paper I, Lemma E.2 specialized to a strict sublevel representation, in the order of the four sets in the statement. -/
theorem four (h : Realizable E) {T₁ T₂ T₃ T₄ : Finset (Finset V)}
    (h₁ : InMonomialFamily E T₁) (h₂ : InMonomialFamily E T₂) (h₃ : InMonomialFamily E T₃) (h₄ : InMonomialFamily E T₄) :
    InMonomialFamily E (T₁ ∩ T₂ ∩ (T₃ ∪ T₄)) ∨ InMonomialFamily E (T₁ ∩ T₂ ∪ (T₃ ∪ T₄)) ∨
    InMonomialFamily E (T₃ ∩ T₄ ∩ (T₁ ∪ T₂)) ∨ InMonomialFamily E (T₃ ∩ T₄ ∪ (T₁ ∪ T₂)) := by
  obtain ⟨f,hf,he⟩ := h
  have sub {T} : InMonomialFamily E T → T ⊆ E := by
    rintro ⟨X,rfl⟩
    exact lift_sub _ _
  have hn {T} (h : InMonomialFamily E T) := (he T (sub h)).mpr h
  -- Index the coordinates of the arbitrary finite ground family by singleton
  -- monomials, so the finite-index formulation of Lemma E.2 applies.
  classical
  let e : ↥E ≃ Fin E.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let read (A : Finset (Finset (Fin E.card))) :=
    E.filter fun x ↦ ∃ h : x ∈ E, {e ⟨x,h⟩} ∈ A
  let write (T : Finset (Finset V)) := E.attach.image fun i ↦
    if i.val ∈ T then ({e i} : Finset (Fin E.card)) else ∅
  have mem (x) (A) : x ∈ read A ↔ ∃ h : x ∈ E, {e ⟨x,h⟩} ∈ A := by
    exact mem_filter.trans ⟨And.right, fun h ↦ ⟨h.choose, h⟩⟩
  have within (A) : read A ⊆ E := fun x hx ↦ ((mem x A).mp hx).choose
  have back {T} (ht : T ⊆ E) : read (write T) = T := by
    ext x
    rw [mem]
    constructor
    · rintro ⟨hx,h⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp h
      split at hi
      · have eq := e.injective (singleton_injective hi)
        subst i
        assumption
      · simp at hi
    · intro hx
      exact ⟨ht hx,mem_image.mpr ⟨⟨x,ht hx⟩,mem_attach _ _,by simp [hx]⟩⟩
  have meet (A B) : read (A ∩ B) = read A ∩ read B := by
    ext x
    simp only [mem_inter, mem]
    grind
  have join (A B) : read (A ∪ B) = read A ∪ read B := by
    ext x
    simp only [mem_union, mem]
    grind
  have sm : GroupSFM.SubmodularOn Finset.univ.powerset (fun A ↦ f (read A)) := by
    intro A B _ _
    simp only [meet, join]
    exact hf _ (within A) _ (within B)
  have neg {T} (h : InMonomialFamily E T) : f (read (write T)) < 0 := by
    rw [back (sub h)]
    exact hn h
  have hh := CongruencySubmodular.fourFamiliesOfNegativeValue _ _ sm
    _ _ _ _ (subset_univ _) (subset_univ _) (subset_univ _) (subset_univ _)
    (neg h₁) (neg h₂) (neg h₃) (neg h₄)
  simp only [he _ (within _)] at hh
  simpa only [meet, join, back (sub h₁), back (sub h₂),
    back (sub h₃), back (sub h₄)] using hh

end GroupOptimization.Monomial
