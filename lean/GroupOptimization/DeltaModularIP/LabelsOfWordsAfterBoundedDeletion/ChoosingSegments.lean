import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.Definitions
import GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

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

/-- Choosing segments in the proof of Lemma K.7. Each index i forbids at most B indices in
`F i`. Choose c indices so none forbids any other. In the application, k = ν, B = c̄_d and
`F i` lists the references heavy for i. The image of the embedding `e` is the chosen set 𝓙. -/
theorem choosingSegments {c B : ℕ}
    (hc : 0 < c) (hk : 1 + c + c ^ 2 * B ≤ k)
    (F : Fin k → Finset (Fin k)) (hF : ∀ i, (F i).card ≤ B) :
    ∃ e : Fin c ↪ Fin k, ∀ i j, i ≠ j → e j ∉ F (e i) := by
  by_cases small : c = 1
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin c) (β := Fin k)
      (by simp; omega)
    exact ⟨e,fun i j ne ↦ (ne (by omega)).elim⟩
  have le : c*(2*B+1) ≤ k := by
    have h := Nat.mul_le_mul_left c (Nat.mul_le_mul_right B (show 2 ≤ c by omega))
    rw [pow_two,mul_assoc] at hk
    rw [mul_add,mul_one]
    omega
  obtain ⟨S,_,card,good⟩ := Flow.IndependentSet.select hF c Finset.univ (by simpa using le)
  let e := (S.equivFinOfCardEq card).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i j ne ↦
    good _ (e i).property _ (e j).property (fun h ↦ ne (e.injective (Subtype.ext h)))⟩

end
end GroupOptimization.DeltaModularIP.Words
end
