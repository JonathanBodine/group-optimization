import GeneralDeltaChallenges.TerminalRestrict
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Restricting the public reading to its live coordinates

On the image of the boundary the restriction is injective and preserves
weight. In particular, the same light generators work for each trace.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Binary Relations Function
open scoped Classical

private theorem simple_iff_pair_weight {M : Type} (x : Bits M) :
    Simple x ↔ x = 0 ∨ wt x = 2 := by
  constructor
  · rintro (eq|⟨a,b,rfl⟩)
    · exact .inl eq
    by_cases eq : a = b
    · exact .inl (by rw [eq,self_pair])
    exact .inr (Set.ncard_eq_two.mpr ⟨a,b,eq,support_pair eq⟩)
  rintro (eq|two)
  · exact .inl eq
  obtain ⟨a,b,ne,eq⟩ := Set.ncard_eq_two.mp two
  exact .inr ⟨a,b,bits_equal (eq.trans (support_pair ne).symm)⟩

theorem restrictPublic : RestrictPublic := by
  intro K _ _ _ M _ X B t inj tr D u card full
  have inject : Set.InjOn u (B : Set K) := by
    intro x hx y hy eq
    apply inj hx hy
    funext i
    by_cases hi : i ∈ D
    · exact congrFun eq ⟨i,hi⟩
    have zero (z : K) (hz : z ∈ B) : t z i = 0 :=
      by_contra fun nz ↦ hi ⟨t z,⟨z,hz,rfl⟩,nz⟩
    rw [zero x hx,zero y hy]
  have weight (x : K) (hx : x ∈ B) : wt (u x) = wt (t x) := by
    have image : Subtype.val '' support (u x) = support (t x) := by
      ext i
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ha
      intro hi
      exact ⟨⟨i,t x,⟨x,hx,rfl⟩,hi⟩,hi,rfl⟩
    rw [wt,wt,← image,Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨⟨?_,inject,?_⟩,?_,?_⟩
  · rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact card.ge
  · rw [← Submodule.map_comp] at full
    exact full
  · intro S sub
    dsimp only [u]
    rw [Submodule.map_comp]
    apply (Submodule.map_mono (f := restrictCoords (ZMod 2) D) (tr S sub)).trans
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨⟨x,hx,rfl⟩,le⟩,rfl⟩
    exact ⟨⟨_,⟨x,hx,rfl⟩,rfl⟩,(weight x hx.2).le.trans le⟩
  intro x hx
  rw [simple_iff_pair_weight,simple_iff_pair_weight,weight x hx]
  apply or_congr_left
  constructor
  · intro h
    rw [inject hx B.zero_mem (h.trans (map_zero _).symm),map_zero]
  intro h
  rw [inj hx B.zero_mem (h.trans (map_zero _).symm),map_zero]

end GroupOptimization.GeneralDeltaIP.Terminal
