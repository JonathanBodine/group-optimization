import Challenges.GroupConstrainedIP.GainGraphs
import Mathlib.Basic.Real.Basic

/-! # Lemma M.6. Short disjoint paths from a fractional family -/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open GainGraphs Finset
open scoped Classical

def PathRounding : Prop :=
  ∀ {n e : ℕ} {G I : Type} [Fintype I] (D : GainMultidigraph (Fin n) (Fin e) G)
    (A B : Finset (Fin n)) (c : Fin e → ℝ) (P : I → ArcPath D)
    (w : I → ℝ) (k : ℕ) (ω : ℝ), 0 ≤ c → Disjoint A B → 1 ≤ k →
    (∀ i, (P i).start ∈ A) → (∀ i, (P i).finish ∈ B) →
    (∀ i, 0 < w i) → (k : ℝ) ≤ ∑ i, w i →
    (∀ v, (∑ i with v ∈ (P i).toWalk.verts, w i) ≤ 1) →
    (∀ i, ((P i).arcs.map c).sum < ω) →
    ∃ L : ArcLinkage D k, L.starts ⊆ A ∧ L.ends ⊆ B ∧
      (∑ i, ((L.path i).arcs.map c).sum) < k * ω

end GroupOptimization.GeneralDeltaIP.AstraWalks
