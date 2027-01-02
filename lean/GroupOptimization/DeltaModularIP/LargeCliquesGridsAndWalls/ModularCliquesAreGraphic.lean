import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.Definitions
import GroupOptimization.DeltaModularIP.Shared.Terminal.Align

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared
open Shared.Terminal in
/-- Lemma 7.5 (Modular cliques are graphic). Let |T| ≥ 4 and suppose pairs span ⟨S⟩ ∩ Q for every
sublist S. If every cut of order ≤ 2 has a spanning side after adjoining all pairs, then t on Q
extends to a linear embedding of W into ev (T ⊕ U) sending each column to zero or a pair. -/
theorem modularCliquesAreGraphic {I W T : Type} [Fintype I] [Fintype T]
    [AddCommGroup W] [Module 𝔽₂ W] [Fintype W] (x : I → W)
    (hspan : Submodule.span 𝔽₂ (Set.range x) = ⊤) (Q : Submodule 𝔽₂ W)
    (t : W →ₗ[𝔽₂] (T → 𝔽₂)) (hT : 4 ≤ Fintype.card T) (hinj : Set.InjOn t (Q : Set W))
    (hfull : Q.map t = ev T) (hmod : Modular x Q t) (hcut : SpanningSide x Q t) :
    ∃ (U : Type) (_ : Fintype U) (ψ : W →ₗ[𝔽₂] (T ⊕ U → 𝔽₂)), Injective ψ ∧
      (∀ w, ψ w ∈ ev (T ⊕ U)) ∧ (∀ w ∈ Q, ψ w = Sum.elim (t w) 0) ∧
      ∀ e, ZeroOrPair (ψ (x e)) := by
  have ev_eq (A : Type) [Fintype A] : ev A = even A := by
    ext z
    simp [ev, evenSpace, even, Relations.parity, LinearMap.sum_apply]
  have pub : Public Q t := ⟨hT, hinj, hfull.trans (ev_eq T)⟩
  have tr : Traces (Set.range x) Q t := by
    intro X hX
    have h := hmod (x ⁻¹' X)
    rw [Set.image_preimage_eq_of_subset hX] at h
    exact h
  let P := {q | q ∈ Q ∧ (support (t q)).ncard = 2}
  have span_pairs : Submodule.span 𝔽₂ P = Q := by
    have le : lin P ≤ Q := Submodule.span_le.mpr fun _ h ↦ h.1
    have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
    have all : even T ≤ (lin P).map t := by
      apply even_le_of_pairs
      intro u v
      by_cases huv : u = v
      · rw [huv, Relations.self_pair]
        exact Submodule.zero_mem _
      have hs : Simple (Relations.pair u v) := .inr ⟨u, v, rfl⟩
      obtain ⟨q, hq, eq⟩ := pub.full.ge hs.mem_even
      exact ⟨q, Submodule.subset_span (show q ∈ P from ⟨hq, by
        rw [eq, Relations.support_pair huv, Set.ncard_pair huv]⟩), eq⟩
    refine le_antisymm le fun q hq ↦ ?_
    obtain ⟨y, hy, eq⟩ := all (pub.full.le ⟨q, hq, rfl⟩)
    exact pub.inj (le hy) hq eq ▸ hy
  have full : whole (Set.range x) Q = ⊤ := by simp [whole, lin, hspan]
  have strong : Strong (Set.range x) Q := by
    intro X hX proper
    by_contra! low
    have cut := hcut (x ⁻¹' X) ∅ (Set.empty_subset _)
    dsimp only at cut
    rw [Submodule.span_empty, bot_sup_eq, Set.sdiff_empty, span_pairs,
      Set.image_preimage_eq_of_subset hX, Set.image_compl_preimage] at cut
    rcases cut (Nat.le_of_lt_succ low) with left | right
    · have le : Q ≤ boundary X (Set.range x \ X) Q :=
        le_inf (by rw [lin, left]; exact le_top) le_sup_left
      exact low.not_ge (pub.lower.trans (Submodule.finrank_mono le))
    exact proper (right.trans full.symm)
  obtain ⟨U, _, ψ, inj, extend, edges⟩ := ambient (Set.range x) Q t pub tr strong
  have sk : Sketch (Set.range x) Q t ψ := ⟨inj, extend, edges⟩
  have mem (w : W) : w ∈ whole (Set.range x) Q := by rw [full]; exact Submodule.mem_top
  exact ⟨U, inferInstance, ψ, fun a b ↦ inj (mem a) (mem b),
    fun w ↦ (ev_eq _).ge (sk.parity pub (mem w)), extend,
    fun e ↦ edges (x e) (Set.mem_range_self e)⟩

end GroupOptimization.DeltaModularIP
end
