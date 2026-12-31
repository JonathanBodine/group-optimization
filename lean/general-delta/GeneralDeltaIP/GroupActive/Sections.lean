import GeneralDeltaIP.GroupActive.Basic

/-! # Transport of sections and their maximum ranks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations.Prune

open Module Function Finset Block Wing
open scoped Classical

variable {E M : Type} {T L : Rel E M} {D : Set M}

theorem center_eq (sub : active T ⊆ D) (S : Set (E ⊕ M)) :
    prune (center T S) D = center (prune T D) (name E D ⁻¹' S) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ht,pin⟩ := mem_center_iff.mp hx
    exact mem_center_iff.mpr ⟨⟨x,ht,rfl⟩,fun i hi ↦ pin (name E D i) hi⟩
  intro hz
  obtain ⟨⟨x,hx,rfl⟩,pin⟩ := mem_center_iff.mp hz
  refine ⟨x,mem_center_iff.mpr ⟨hx,?_⟩,rfl⟩
  rintro (e|m) hi
  · exact pin (.inl e) hi
  by_cases hm : m ∈ D
  · exact pin (.inr ⟨m,hm⟩) hi
  exact outside sub hx hm

theorem sectioned (sub : active T ⊆ D) (sec : Section T L) :
    Section (prune T D) (prune L D) := by
  obtain ⟨S,rfl⟩ := sec
  exact ⟨_,center_eq sub S⟩

theorem section_preimage (sub : active T ⊆ D) {U} (sec : Section (prune T D) U) :
    ∃ L, Section T L ∧ prune L D = U := by
  obtain ⟨S,rfl⟩ := sec
  have hin : Injective (name E D) := by
    rintro (a|a) (b|b) <;> simp [name,Subtype.ext_iff]
  exact ⟨_,⟨name E D '' S,rfl⟩,by rw [center_eq sub,Set.preimage_image_eq _ hin]⟩

theorem clean (sub : active T ⊆ D) : Clean (prune T D) ↔ Clean T := by
  constructor
  · intro h x hx nz
    have ne : cut E D x ≠ 0 := by
      intro eq
      exact nz (inj sub hx T.zero_mem (eq.trans (map_zero _).symm))
    rw [← recover sub hx,pad_weight]
    exact h _ ⟨x,hx,rfl⟩ ne
  rintro h _ ⟨x,hx,rfl⟩ nz
  have ne : x ≠ 0 := fun eq ↦ nz (by rw [eq,map_zero])
  rw [← pad_weight,recover sub hx]
  exact h x hx ne

theorem maximum [Fintype E] [Fintype M] {s r : ℕ} (sub : active T ⊆ D) (h : Maximum T s r) :
    Maximum (prune T D) s r := by
  obtain ⟨L,sec,cl,hr,ha⟩ := h.1
  have inL := subset sec.le sub
  refine ⟨⟨_,sectioned sub sec,(clean inL).mpr cl,(rank inL).trans hr,
    (Prune.count inL).trans ha⟩,?_⟩
  intro U secU clU
  obtain ⟨V,secV,rfl⟩ := section_preimage sub secU
  have inV := subset secV.le sub
  rw [rank inV,Prune.count inV]
  exact h.2 V secV ((clean inV).mp clU)

end GroupOptimization.GeneralDeltaIP.Relations.Prune
