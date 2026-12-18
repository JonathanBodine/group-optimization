module

public import GroupOptimization.Local.Sumsets

/-!
# Enlarging the forbidden set

Claim C.B, increase in the size of Z. Reverting any subset of a set of distinguished tables gives
a family of translated obstructions. Minimality of the number of nondefaults
ensures that every nonempty switch moves out of the old forbidden set. In that
case the new union gains one element per distinguished table. If no nondefault
was needed, a single nontrivial switch suffices when the period group is trivial.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {G ι : Type*} [AddCommGroup G] [Fintype G]
variable {I B : Finset ι} {Z : Finset G} {u : G} {δ : ι → G}

/-- A new label t is forbidden when some switch returns the original total to Z. -/
def enlarged (Z : Finset G) (u : G) (δ : ι → G) (I : Finset ι) : Finset G :=
  univ.filter fun t ↦ ∃ B ⊆ I, t + u + ∑ j ∈ B, δ j ∈ Z

@[simp] theorem mem_enlarged {t : G} :
    t ∈ enlarged Z u δ I ↔ ∃ B ⊆ I, t + u + ∑ j ∈ B, δ j ∈ Z := by
  simp [enlarged]

theorem zero_mem_enlarged (hu : u ∈ Z) : 0 ∈ enlarged Z u δ I :=
  mem_enlarged.mpr ⟨∅, empty_subset _, by simpa using hu⟩

/-- The translates of Z and of the nonzero subset sums fit disjointly inside
the enlarged set. The complementary subset realizes the second translation. -/
theorem card_enlarged (hu : u ∈ Z)
    (hf : ∀ B ⊆ I, B.Nonempty → u + ∑ j ∈ B, δ j ∉ Z) :
    Z.card + I.card ≤ (enlarged Z u δ I).card := by
  let t := ∑ j ∈ I, δ j
  let f (z : G) := z - u - t
  let g (z : G) := z - t
  let C := (changes δ I).erase 0
  have hi : I.card ≤ C.card := by
    have h := card_changes (I := I) (a := δ) (fun B hb hn he ↦
      hf B hb hn (by simpa [he] using hu))
    unfold C
    rw [card_erase_of_mem zero_mem_changes]
    omega
  have hsub : Z.image f ∪ C.image g ⊆ enlarged Z u δ I := by
    intro x hx
    apply mem_enlarged.mpr
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      exact ⟨I, Subset.rfl, by rw [show f z + u + ∑ j ∈ I, δ j = z by unfold f t; abel]; exact hz⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨B, hb, rfl⟩ := mem_changes.mp (mem_erase.mp hz).2
    refine ⟨I \ B, sdiff_subset, ?_⟩
    have he : g (∑ j ∈ B, δ j) + u + ∑ j ∈ I \ B, δ j = u := by
      unfold g t
      rw [← sum_sdiff hb]
      abel
    rwa [he]
  have hd : Disjoint (Z.image f) (C.image g) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, he⟩ := mem_image.mp hy
    obtain ⟨hn, hmem⟩ := mem_erase.mp hb
    obtain ⟨B, hBi, rfl⟩ := mem_changes.mp hmem
    have hne : B.Nonempty := by
      by_contra! hem
      simp [hem] at hn
    apply hf B hBi hne
    have heq : u + ∑ j ∈ B, δ j = z := calc
      _ = u + (g (∑ j ∈ B, δ j) + t) := by unfold g; abel
      _ = z := by rw [he]; unfold f; abel
    rwa [heq]
  have h := card_le_card hsub
  have hfi : Function.Injective f := fun _ _ he ↦ sub_left_inj.mp (sub_left_inj.mp he)
  have hgi : Function.Injective g := fun _ _ he ↦ sub_left_inj.mp he
  rw [card_union_of_disjoint hd, card_image_of_injective _ hfi, card_image_of_injective _ hgi] at h
  exact le_trans (Nat.add_le_add_left hi _) h

/-- One alternate label gains at least one new obstruction under aperiodicity. -/
theorem card_enlarged_single {j : ι} (hap : ∀ z ∈ periods Z, z = 0)
    (hne : δ j ≠ 0) :
    Z.card + 1 ≤ (enlarged Z u δ {j}).card := by
  let f (z : G) := z - u
  have hi : Function.Injective f := fun _ _ he ↦ sub_left_inj.mp he
  suffices h : Z.image f ⊂ enlarged Z u δ {j} by
    have := card_lt_card h
    rwa [card_image_of_injective _ hi] at this
  constructor
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact mem_enlarged.mpr ⟨∅, empty_subset _, by simpa [f] using hz⟩
  intro hsub
  apply hne
  apply neg_eq_zero.mp
  apply hap
  refine mem_periods.mpr fun z hz ↦ ?_
  have h : z - u - δ j ∈ enlarged Z u δ {j} := by
    refine mem_enlarged.mpr ⟨{j}, Subset.rfl, ?_⟩
    rw [sum_singleton, show z - u - δ j + u + δ j = z by abel]
    exact hz
  obtain ⟨x, hx, he⟩ := mem_image.mp (hsub h)
  have heq : -δ j + z = x := calc
    _ = z - u - δ j + u := by abel
    _ = x := by rw [← he]; unfold f; abel
  rwa [heq]

end GroupOptimization.Positive.Local
