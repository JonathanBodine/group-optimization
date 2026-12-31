import GeneralDeltaChallenges.TrackContacts

/-! # Counting failed connections at linkage endpoints

The forward estimate tests all selected starts inside the center.
The backward estimate tests all ends unable to reach the center.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Access

open Finset DirectedPaths
open scoped Classical

variable {U : Type} [DecidableEq U] {D : Digraph U} {s : ℕ} {a b : Fin s → U}

theorem forward (X T : Finset U) (inj : Function.Injective a)
    (transfer : ∀ S ⊆ univ.image a, S.card ≤
      ((univ.image b).filter (fun y ↦ ∃ x ∈ S, WalkAvoiding D x y X)).card + 2*X.card) :
    (univ.filter fun i ↦ ¬ ∃ x ∈ T, WalkAvoiding D x (b i) X).card ≤
      (univ.filter fun i ↦ a i ∉ T).card + 2*X.card := by
  let good := univ.filter (fun i ↦ a i ∈ T)
  let reach := univ.filter (fun i ↦ ∃ x ∈ T, WalkAvoiding D x (b i) X)
  have h := transfer (good.image a) (image_mono a (subset_univ _))
  rw [card_image_of_injective _ inj] at h
  have sub : ((univ.image b).filter (fun y ↦ ∃ x ∈ good.image a, WalkAvoiding D x y X))
      ⊆ reach.image b := by
    intro y hy
    obtain ⟨hit, x, hx, walk⟩ := mem_filter.mp hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hit
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, _, (mem_filter.mp hj).2, walk⟩, rfl⟩
  have le := h.trans (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _)
  have src : good.card + (univ.filter fun i ↦ a i ∉ T).card = s :=
    (card_filter_add_card_filter_not _).trans (card_univ.trans (Fintype.card_fin _))
  have dst : reach.card + (univ.filter fun i ↦ ¬ ∃ x ∈ T, WalkAvoiding D x (b i) X).card = s :=
    (card_filter_add_card_filter_not _).trans (card_univ.trans (Fintype.card_fin _))
  omega

theorem backward (X T : Finset U) (inj : Function.Injective a)
    (transfer : ∀ S ⊆ univ.image a, S.card ≤
      ((univ.image b).filter (fun y ↦ ∃ x ∈ S, WalkAvoiding D x y X)).card + 2*X.card) :
    (univ.filter fun i ↦ ¬ ∃ y ∈ T, WalkAvoiding D (a i) y X).card ≤
      (univ.filter fun i ↦ b i ∉ T).card + 2*X.card := by
  let bad := univ.filter (fun i ↦ ¬ ∃ y ∈ T, WalkAvoiding D (a i) y X)
  have h := transfer (bad.image a) (image_mono a (subset_univ _))
  rw [card_image_of_injective _ inj] at h
  have sub : ((univ.image b).filter (fun y ↦ ∃ x ∈ bad.image a, WalkAvoiding D x y X))
      ⊆ (univ.filter (fun i ↦ b i ∉ T)).image b := by
    intro y hy
    obtain ⟨hit, x, hx, walk⟩ := mem_filter.mp hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hit
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,
      fun mem ↦ (mem_filter.mp hj).2 ⟨_, mem, walk⟩⟩, rfl⟩
  exact h.trans (Nat.add_le_add_right ((card_le_card sub).trans card_image_le) _)

omit [DecidableEq U] in
theorem hits (P : Linkage D s) (X : Finset U) :
    (univ.filter (fun i ↦ ¬ (P.paths i).toDirWalk.Avoids X)).card ≤ X.card := by
  let B := univ.filter (fun i ↦ ¬ (P.paths i).toDirWalk.Avoids X)
  have hit (i : B) : ∃ x : X, x.val ∈ (P.paths i.val).verts := by
    have h := (mem_filter.mp i.property).2
    unfold DirWalk.Avoids at h
    push Not at h
    obtain ⟨x, hx, mem⟩ := h
    exact ⟨⟨x, mem⟩, hx⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact P.disjoint (fun same ↦ ne (Subtype.ext same)) (hf i) (by rw [eq]; exact hf j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

end GroupOptimization.GeneralDeltaIP.Flow.Access
