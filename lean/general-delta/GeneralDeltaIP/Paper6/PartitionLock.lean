import GeneralDeltaChallenges.Paper6PartitionCode
import GeneralDeltaIP.Paper6.ArityPartition
import GeneralDeltaIP.RegularCuts.Results
import GeneralDeltaIP.RegularMin.Results

/-! # Closing a cut under all the current class equalities

Each class is made a complete directed subgraph of the implication
graph. Across classes the predicted entries remain unchanged.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions

open Finset Matrix Function Binary Block
open GroupSFM GroupSFM.Machine BinaryCode RecoverRegular
open scoped Classical

variable {n m d : ℕ} {U : Space n} {K S X : Finset (Fin n)} {p q : Fin n → Fin n}
  {B C : Mat n} {b : Bool}

def lock (p : Fin n → Fin n) (B C : Mat n) : Mat n :=
  Matrix.of fun i j ↦ if p i = p j then B i j + 1 else C i j

def close (p : Fin n → Fin n) (B C : Mat n) (X : Finset (Fin n)) :=
  flood B (lock p B C) X

theorem crosses (i j : Fin n) (hi : i ∈ close p B C X) (hj : j ∉ close p B C X) :
    p i ≠ p j ∧ B i j = C i j := by
  have eq : B i j = lock p B C i j := by
    by_contra ne
    obtain ⟨u,hu,h⟩ := reach_flood.mp hi
    have step : (i,j) ∈ faults B (lock p B C) := mem_filter.mpr ⟨mem_univ _,ne⟩
    exact hj (reach_flood.mpr ⟨u,hu,h.tail step⟩)
  by_cases same : p i = p j
  · simp [lock,same] at eq
  exact ⟨same,by simpa [lock,same] using eq⟩

theorem closed (p : Fin n → Fin n) (B C : Mat n) (X : Finset (Fin n)) :
    Whole p (↑(close p B C X)) ∧ (rect B (close p B C X) (close p B C X)ᶜ).rank ≤ C.rank := by
  constructor
  · intro i j eq hi
    by_contra hj
    exact (crosses i j hi hj).1 eq
  let T := close p B C X
  have e : rect B T Tᶜ = rect C T Tᶜ := by
    ext i j
    exact (crosses i.val j.val i.property (mem_compl.mp j.property)).2
  rw [e]
  exact rank_submatrix_le _ _ _

theorem fits (w : Whole p (↑S)) (sub : X ⊆ S) (ok : ∀ i ∈ S, ∀ j ∈ Sᶜ, B i j = C i j) :
    X ⊆ close p B C X ∧ close p B C X ⊆ S := by
  have h := flood_ok B (lock p B C) X
  refine ⟨h.1,h.2.2 S sub fun i hi j hj ↦ ?_⟩
  have ne : p i ≠ p j := fun e ↦ mem_compl.mp hj (w e hi)
  simpa only [lock,of_apply,ite_eq_right ne] using ok i hi j hj

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions
