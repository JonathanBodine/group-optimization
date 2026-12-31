import GeneralDeltaChallenges.InteriorLift
import GeneralDeltaIP.GridTestShrink.Results
import GeneralDeltaIP.GridRead.Results

/-! # Explicit contraction on equivalence classes of vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

theorem contract : Contract := by
  intro E I V a z P f
  let q := signatures a z P
  have same (i) (hi : i ∈ P) : q (a i) = q (z i) := by
    funext u
    exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ (u.property i hi)
  refine ⟨?_,same⟩
  ext x
  rw [mem_pinRead]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,zero,rfl⟩
    exact ⟨fun v ↦ v (⟨u,zero⟩ : {u : Bits V // ∀ e ∈ P, Clique.cuts a z u e = 0}),rfl⟩
  rintro ⟨g,rfl⟩
  refine ⟨_,⟨g ∘ q,rfl⟩,?_,rfl⟩
  intro i hi
  change g (q (a i)) + g (q (z i)) = 0
  rw [same i hi,CharTwo.add_self_eq_zero]

theorem independent_pins [Fintype E] (minor : HasMinor U X) :
    ∃ (P : Set E) (f : I → E), Injective f ∧ (∀ i, f i ∉ P) ∧
      project U P = ⊤ ∧ pinRead U P f = X := by
  obtain ⟨D,f,inj,off,eq⟩ := (readMinor _ _).mp minor
  obtain ⟨P,sub,_,span,ind⟩ := rank_extend U ∅ D
  rw [Set.empty_union,Set.empty_union] at span
  rw [Set.empty_union,rank_empty,zero_add] at ind
  refine ⟨P,f,inj,fun i hi ↦ off i (sub hi),?_,?_⟩
  · apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact ind
  change copies (Block.center U P) f = X
  rw [center_eq_of_rank sub span]
  exact eq

end GroupOptimization.GeneralDeltaIP.Interior
