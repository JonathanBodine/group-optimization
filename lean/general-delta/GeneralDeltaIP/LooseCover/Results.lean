import GeneralDeltaChallenges.LoosePorts
import GeneralDeltaIP.LinkCover.Next
import GeneralDeltaIP.CriticalLift.Sites

/-! # A partial cover from a linkage with unused terminals

Omit exactly the path ends on the source side and the mates of the
path starts on the target side. The successor construction gives an
injection between these complements. Both omit one vertex per path,
so the injection is onto.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset DirectedPaths LinkCover
open scoped Classical

namespace LooseCover

variable {U : Type} {D : Digraph U} {n : ℕ} {S T : Finset U}

theorem ends_card [DecidableEq U] (L : Linkage D n) : L.ends.card = n := by
  unfold Linkage.ends
  rw [card_image_of_injOn, card_univ, Fintype.card_fin]
  intro i _ j _ eq
  have mem (k) : (L.paths k).finish ∈ (L.paths k).verts := List.getLast_mem _
  have same : (L.paths i).finish = (L.paths j).finish := eq
  exact by_contra fun ne ↦ L.disjoint ne (mem i) (same.symm ▸ mem j)

theorem choose_steps (joins : Joins D S T n) :
    ∃ X Y : Finset U, X ⊆ T ∧ Y ⊆ S ∧ X.card = n ∧ Y.card = n ∧
      ∃ (L : Linkage D n) (next : U → U), ∀ x, x ∉ X → Next L x (next x) ∧ next x ∉ Y := by
  obtain ⟨L, left, right⟩ := joins
  have pick (x) : ∃ y, x ∉ L.ends → Next L x y := by
    by_cases hx : x ∈ L.ends
    · exact ⟨x, fun miss ↦ (miss hx).elim⟩
    obtain ⟨y, hy⟩ := successor L x hx
    exact ⟨y, fun _ ↦ hy⟩
  choose next step using pick
  exact ⟨L.ends, L.starts, right, left, ends_card L, starts_card L, L, next,
    fun x hx ↦ ⟨step x hx, (step x hx).not_start⟩⟩

private theorem bijective {σ : U → U} (size : S.card = T.card) (maps : Set.MapsTo σ S T)
    (inj : Set.InjOn σ S) : Set.BijOn σ S T := by
  have eq : S.image σ = T :=
    eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ hx ↦ maps hx))
      (by rw [card_image_of_injOn inj, size])
  refine ⟨maps, inj, ?_⟩
  intro y hy
  exact mem_image.mp (eq.symm ▸ (show y ∈ T from hy))

private theorem partial_of_inj [Fintype U] {σ : U → U} {E : U → U → Prop}
    (size : S.card = T.card) (maps : ∀ x, x ∉ S → σ x ∉ T)
    (inj : ∀ x, x ∉ S → ∀ y, y ∉ S → σ x = σ y → x = y)
    (allowed : ∀ x, x ∉ S → E x (σ x)) : PartialCover E univ S T := by
  refine ⟨σ, ?_, fun x hx ↦ allowed x (mem_sdiff.mp hx).2⟩
  rw [← coe_sdiff, ← coe_sdiff]
  apply bijective
  · rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), size]
  · exact fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, maps x (mem_sdiff.mp hx).2⟩
  exact fun x hx y hy ↦ inj x (mem_sdiff.mp hx).2 y (mem_sdiff.mp hy).2

end LooseCover

theorem LooseCover.exact_size {V : Type} [Fintype V] {D : Digraph (State V)}
    {S : Finset (State V)} {n : ℕ} (joins : Joins D S (S.image mate) n) :
    ∃ X Y : Finset (State V), X ⊆ S.image mate ∧ Y ⊆ S.image mate ∧
      X.card = n ∧ Y.card = n ∧ PartialCover (Edge D) univ X Y := by
  obtain ⟨X, Y, right, left, sizeX, sizeY, L, next, step⟩ := LooseCover.choose_steps joins
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  refine ⟨X, Y.image mate, right, image_mono _ left, sizeX,
    by rw [card_image_of_injective _ inj, sizeY], ?_⟩
  apply LooseCover.partial_of_inj (σ := mate ∘ next)
  · rw [card_image_of_injective _ inj, sizeX, sizeY]
  · intro x hx mem
    obtain ⟨y, hy, eq⟩ := mem_image.mp mem
    exact (step x hx).2 (inj eq ▸ hy)
  · intro x hx y hy eq
    exact (step x hx).1.injective ((inj eq).symm ▸ (step y hy).1)
  intro x hx
  rcases (step x hx).1.adj with same | edge
  · exact Or.inl (congrArg mate same.symm)
  exact Or.inr (by simpa only [Function.comp_apply, mate_twice] using edge)

theorem looseCover : LooseCover := by
  intro V _ D S n _ joins
  obtain ⟨X,Y,sx,sy,nx,_,h⟩ := LooseCover.exact_size joins
  exact ⟨X,Y,sx,sy,nx.ge,h⟩

end GroupOptimization.GeneralDeltaIP.Flow
