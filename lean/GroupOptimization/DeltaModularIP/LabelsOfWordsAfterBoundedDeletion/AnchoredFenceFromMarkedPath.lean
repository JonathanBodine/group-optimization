import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.AnchoredFenceFromMarkedPathExplicit
import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.LossesAfterDeletion

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared
/-! ## K.7. An anchored fence from a marked path -/

/-- Lemma K.8 (Anchored fence from a marked path). With c = q + 1 in Lemma K.7, the uniform
threshold d_* = max (ℓ₀ + 1) (νn) forces a mate-free fence with anchoring congestion at most ten
under (M). For every such fence with columns disjoint over H and every deletion |X| ≤ ℓ₀,
at most 100|X| columns are lost. -/
theorem anchoredFenceFromMarkedPath (q b₀ r₀ ℓ₀ : ℕ) (hb : 2 ≤ b₀) (hr : 2 ≤ r₀)
    (hℓ : 1 ≤ ℓ₀) :
    ∃ dStar : ℕ, ℓ₀ < dStar ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] (H : SignedGraph V E) (d : ℕ)
        (A : Finset V) (Ω : Finset V → Set (State V)) (M : Path (cover H)),
        dStar ≤ d → MarkedPath H q d A Ω M →
        HasAnchoredFence (cover H) A r₀ b₀ 10 ∧
          ∀ F : Fence (cover H) r₀ b₀, F.MateFree → Anchored A F.col 10 →
            (Pairwise fun i j ↦ DisjointOver (F.col i).states (F.col j).states) →
            ∀ X : Finset V, X.card ≤ ℓ₀ → losses F X (Ω X) ≤ 100 * X.card := by
  let s := s₀ b₀ r₀
  let c := q + 1
  let n := max (2 * u q s c) (16 * c * z s)
  let cBar := cDense s n (1 / (2 * (c : ℝ)))
  let ν := 1 + c + c^2 * cBar
  refine ⟨max (ℓ₀ + 1) (ν * n), lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), ?_⟩
  intro V E _ _ H d A Ω M hd hM
  constructor
  · exact anchoredFenceFromMarkedPathExplicit hM hb hr c (Nat.lt_succ_self q)
      ((le_max_right _ _).trans hd)
  · intro F _ anchor cols X hx
    have hxd : X.card < d := lt_of_lt_of_le (hx.trans_lt
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))) hd
    exact (lossesAfterDeletion hM F cols anchor X hxd).trans
      (Nat.mul_le_mul_right _ (by decide))

end
end GroupOptimization.DeltaModularIP.Words
end
