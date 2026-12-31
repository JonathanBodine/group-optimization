import GeneralDeltaIP.OddRemnants.Cycle

/-! # Removing one orbit of a permutation cover -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Remnants

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A : Finset U} {σ : U → U}

private theorem restrict_perm (perm : Set.BijOn σ A A) {S : Finset U} (sub : S ⊆ A)
    (closed : ∀ z ∈ S, σ z ∈ S) : Set.BijOn σ S S := by
  have inj : Set.InjOn σ S := fun _ h _ k ↦ perm.injOn (sub h) (sub k)
  have eq : S.image σ = S := eq_of_subset_of_card_le (image_subset_iff.mpr closed)
    (card_image_iff.mpr inj).ge
  refine ⟨fun _ h ↦ closed _ h, inj, ?_⟩
  intro y hy
  have h : y ∈ S.image σ := eq.symm ▸ (show y ∈ S from hy)
  exact mem_image.mp h

theorem split (sym : ∀ ⦃x y⦄, E x y → E y x) (ne : A.Nonempty) (cov : Covers E A) :
    ∃ S ⊆ A, S.Nonempty ∧ Covers E (A \ S) ∧ (Pairs E S ∨ Flexible E S) := by
  obtain ⟨σ, perm, edges⟩ := cov
  let C := A.powerset.filter fun S ↦ S.Nonempty ∧ ∀ z ∈ S, σ z ∈ S
  have hA : A ∈ C := mem_filter.mpr
    ⟨mem_powerset.mpr le_rfl, ne, fun _ hz ↦ perm.mapsTo hz⟩
  obtain ⟨S, hs, best⟩ := C.exists_min_image card ⟨A, hA⟩
  obtain ⟨m, pos, closed⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp m
  have res := restrict_perm perm sub closed
  refine ⟨S, sub, pos, ⟨σ, ?_, fun _ h ↦ edges _ (mem_sdiff.mp h).1⟩,
    cycle_cases sym pos res (fun _ h ↦ edges _ (sub h)) ?_⟩
  · apply restrict_perm perm sdiff_subset
    intro z hz
    obtain ⟨inA, out⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨perm.mapsTo inA, fun h ↦ ?_⟩
    obtain ⟨y, hy, eq⟩ := res.surjOn h
    exact out (perm.injOn (sub hy) inA eq ▸ (show y ∈ S from hy))
  intro T incl ht next
  have h : T ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (incl.trans sub), ht, next⟩
  exact (eq_of_subset_of_card_le incl (best _ h)).ge

end GroupOptimization.GeneralDeltaIP.Flow.Remnants
