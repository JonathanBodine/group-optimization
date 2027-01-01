import GeneralDeltaIP.AstraWalks.LocalEval
import GeneralDeltaIP.AstraWalks.Nested

/-! # Rank stabilization in boundedly many deletions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]

theorem stable_after {U : Type} [DecidableEq U] (r : Finset U → ℕ)
    (mon : ∀ A B, r (A ∪ B) ≤ r A) (b n : ℕ) (O : Finset U) (h : r O ≤ n) :
    ∃ B : Finset U, Disjoint O B ∧ B.card ≤ n*b ∧
      ∀ R : Finset U, R.card ≤ b → r (O ∪ B ∪ R) = r (O ∪ B) := by
  induction n generalizing O with
  | zero =>
    refine ⟨∅,by simp,by simp,fun R _ ↦ ?_⟩
    rw [union_empty]
    exact (mon O R).antisymm (by omega)
  | succ n ih =>
    by_cases t : ∀ R : Finset U, R.card ≤ b → r (O ∪ R) = r O
    · exact ⟨∅,by simp,by simp,by simpa⟩
    push Not at t
    obtain ⟨R,a,z⟩ := t
    have d := mon O R
    obtain ⟨C,_,s,u⟩ := ih (O ∪ R) (by omega)
    have e : O ∪ ((R ∪ C) \ O) = O ∪ R ∪ C := by ext; simp
    refine ⟨(R ∪ C) \ O,disjoint_sdiff_self_right,?_,?_⟩
    · apply (card_le_card sdiff_subset).trans
      have w := card_union_le R C
      rw [Nat.succ_mul]
      omega
    rw [e]
    exact u

variable [Fintype I] [Fintype P]

theorem rank_delta (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (side : P → Bool) (ψ : AddChar G ℂ) (ω : ℂ) (O R : Finset (I ⊕ P)) :
    (delta f p γ side ψ ω (O ∪ R)).rank ≤ (delta f p γ side ψ ω O).rank := by
  apply rankSpecial (M := affected f p R)
  intro i j
  exact (of_eval (more f p γ 1 O R i j)).sub
    (((sends_const _ (ratio ω (side i))).mul (of_eval (more f p γ ψ O R i j))).mul
      (sends_const _ (ratio ω (side j))))

theorem stabilize : Stabilize := by
  intro V I P G _ _ _ f p γ side ψ ω O c b₀ r h
  exact stable_after r (rank_delta f p γ side ψ ω) b₀ (4*c) O h

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports