import GeneralDeltaIP.Paper6.ArityRank

/-! # Dense Boolean reachability with a fixed number of passes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {n : ℕ}

namespace Flood

def next (Q : Query n) (T : Finset (Fin n)) : Finset (Fin n) :=
  T ∪ univ.filter fun j ↦ ∃ i ∈ T, Q.arc i j = true

def step (Q : Query n) (A : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => A ∪ Q.sources
  | k+1 => next Q (step Q A k)

def accepts (Q : Query n) (A B : Finset (Fin n)) : Bool :=
  decide (Disjoint (step Q A n) (B ∪ Q.targets))

variable (Q : Query n) (A : Finset (Fin n)) {T : Finset (Fin n)}

theorem mem {j} :
    j ∈ next Q T ↔ j ∈ T ∨ ∃ i ∈ T, Q.arc i j = true := by simp [next]

theorem keep : T ⊆ next Q T := fun _ h ↦ (mem _).mpr (.inl h)

theorem start (k : ℕ) : step Q A 0 ⊆ step Q A k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact Subset.trans ih (keep Q)

theorem stable_or (k : ℕ) :
    next Q (step Q A k) = step Q A k ∨ k ≤ (step Q A k).card := by
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    rw [step]
    by_cases eq : next Q (step Q A k) = step Q A k
    · exact .inl (by rwa [eq])
    exact .inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left eq)
      (card_lt_card ⟨keep Q,fun h ↦ eq (Subset.antisymm h (keep Q))⟩)))

theorem stable : next Q (step Q A n) = step Q A n := by
  rcases stable_or Q A n with done|full
  · exact done
  exact eq_of_subset_of_card_le (keep Q)
    ((show (next Q (step Q A n)).card ≤ n by simpa using card_le_univ (next Q (step Q A n))).trans full) |>.symm

theorem inside (k : ℕ) : ↑(step Q A k) ⊆ Q.reached A := by
  induction k with
  | zero => exact fun j h ↦ ⟨j,mem_union.mp h,.refl⟩
  | succ k ih =>
    intro j hj
    rcases (mem Q).mp hj with old | ⟨i,hi,arc⟩
    · exact ih old
    obtain ⟨u,hu,path⟩ := ih hi
    exact ⟨u,hu,path.tail arc⟩

theorem reach : ↑(step Q A n) = Q.reached A := by
  refine Set.Subset.antisymm (inside Q A n) ?_
  rintro j ⟨i,hi,path⟩
  induction path with
  | refl => exact start Q A n (mem_union.mpr hi)
  | tail _ arc ih =>
    exact show _ ∈ step Q A n by rw [← stable]; exact (mem Q).mpr (.inr ⟨_,ih,arc⟩)

theorem check (B : Finset (Fin n)) : accepts Q A B = true ↔ Q.accepts A B := by
  simp only [accepts,decide_eq_true_eq, Query.accepts,← reach, ← coe_union,
    Finset.disjoint_left,Set.disjoint_left,mem_coe]

end Flood

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
