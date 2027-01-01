import GeneralDeltaChallenges.AstraPackingWords

/-! # Theorem 17.3. Periods and growth of subset sums -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word

open Finset
open scoped Classical

namespace Pin

variable {G V : Type} [AddCommGroup G] {f : V → G}
  {Y : Finset V} {x : V}


def periods (S : Finset G) : AddSubgroup G where
  carrier := {d | ∀ u ∈ S, d + u ∈ S}
  zero_mem' := by intro u h; rwa [zero_add]
  add_mem' := by
    intro d e hd he u hu
    rw [add_assoc]
    exact hd _ (he u hu)
  neg_mem' := by
    intro d hd u hu
    have eq : S.image (fun v ↦ d+v) = S := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr hd) ?_
      rw [card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)]
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (show u ∈ S.image (fun v ↦ d+v) from eq.symm ▸ hu)
    rwa [neg_add_cancel_left]

def sums (f : V → G) (Y : Finset V) := Y.powerset.image fun X ↦ ∑ x ∈ X, f x

theorem mem {g : G} : g ∈ sums f Y ↔ ∃ X ⊆ Y, (∑ x ∈ X, f x) = g := by
  simp only [sums,mem_image,mem_powerset]

theorem insert_iff (h : x ∉ Y) {g : G} :
    g ∈ sums f (insert x Y) ↔ g ∈ sums f Y ∨ ∃ t ∈ sums f Y, g = f x + t := by
  constructor
  · intro a
    obtain ⟨U,sub,rfl⟩ := mem.mp a
    by_cases hx : x ∈ U
    · refine .inr ⟨_,mem.mpr ⟨U.erase x,?_,rfl⟩,(add_sum_erase U f hx).symm⟩
      intro y hy
      obtain ⟨ne,uy⟩ := mem_erase.mp hy
      exact (mem_insert.mp (sub uy)).resolve_left ne
    refine .inl (mem.mpr ⟨U,?_,rfl⟩)
    intro y hy
    exact (mem_insert.mp (sub hy)).resolve_left fun e ↦ hx (e ▸ hy)
  rintro (a|⟨t,b,rfl⟩)
  · obtain ⟨U,sub,rfl⟩ := mem.mp a
    exact mem.mpr ⟨U,sub.trans (subset_insert x _),rfl⟩
  obtain ⟨U,sub,rfl⟩ := mem.mp b
  exact mem.mpr ⟨insert x U,insert_subset_insert x sub,sum_insert (fun a ↦ h (sub a))⟩

theorem extend (h : x ∉ Y) :
    periods (sums f Y) ≤ periods (sums f (insert x Y)) := by
  intro d hd g hg
  rw [insert_iff h] at hg ⊢
  rcases hg with a|⟨t,b,rfl⟩
  · exact .inl (hd _ a)
  exact .inr ⟨_,hd _ b,add_left_comm _ _ _⟩

theorem growth (h : x ∉ Y) (bad : f x ∉ periods (sums f Y)) :
    (sums f Y).card < (sums f (insert x Y)).card := by
  refine card_lt_card ⟨fun g hg ↦ (insert_iff h).mpr (.inl hg),fun le ↦ bad ?_⟩
  intro t ht
  exact le ((insert_iff h).mpr (.inr ⟨t,ht,rfl⟩))

end Pin

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
