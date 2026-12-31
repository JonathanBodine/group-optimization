import GeneralDeltaIP.BranchCode.Contract

/-! # Selecting an actual panel candidate of minimum price

Missing entries have a false tag. Their payload is never used as a numerical
bound. Ties are settled by the machine's deterministic index selector.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.Panel.Selection

open Matrix GroupSFM.Machine GroupConstrainedIP
open scoped Classical

structure Entry (n : ℕ) where
  tag : Bool
  x : Fin n → ℤ
  empty : tag ≠ true → x = 0

variable {n l : ℕ}

def encode (a : Entry n) : Value :=
  .pair (.bit a.tag) (if a.tag then .integerVector a.x else .bit false)

theorem shape {v : Value} (h : Candidate (n := n) v) : ∃ a : Entry n, v = encode a := by
  rcases h with h | ⟨x,h⟩
  · exact ⟨⟨false,0,fun _ ↦ rfl⟩,h⟩
  exact ⟨⟨true,x,fun ht ↦ (ht rfl).elim⟩,h⟩

private theorem present {a : Entry n} {y : Fin n → ℤ}
    (h : encode a = withResult (.integerVector y)) : a.tag = true ∧ a.x = y := by
  have ht := Value.bit.inj (Value.pair.inj h).1
  have hv : Value.integerVector a.x = .integerVector y := by
    simpa only [encode, withResult, ite_eq_left ht] using (Value.pair.inj h).2
  refine ⟨ht,funext fun j ↦ ?_⟩
  exact Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun (eq_of_heq (Value.vec.inj hv).2) j))

variable (c : Fin n → ℤ) (a : Fin l → Entry n)

def Wins (i : Fin l) : Prop :=
  (a i).tag = true ∧ ∀ j, (a j).tag = true → c ⬝ᵥ (a i).x ≤ c ⬝ᵥ (a j).x

theorem exists_winner (h : ∃ i, (a i).tag = true) : ∃ i, Wins c a i := by
  let S := Finset.univ.filter fun i ↦ (a i).tag = true
  have mem (j) : j ∈ S ↔ (a j).tag = true := by simp [S]
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image S (fun k ↦ c ⬝ᵥ (a k).x) ⟨i,(mem i).mpr hi⟩
  exact ⟨j,(mem j).mp hj,fun k hk ↦ hm k ((mem k).mpr hk)⟩

theorem best {i : Fin l} (h : Wins c a i) :
    Best c (fun j ↦ encode (a j)) (encode (a i)) := by
  refine Or.inr ⟨(a i).x,i,?_,rfl,?_⟩
  · simp [encode,withResult,h.1]
  intro j y hy
  obtain ⟨ht,rfl⟩ := present hy
  exact h.2 j ht

theorem missing (h : ¬ ∃ i, (a i).tag = true) :
    Best c (fun j ↦ encode (a j)) noResult := by
  refine Or.inl ⟨rfl,fun i ↦ ?_⟩
  have ht := Bool.eq_false_iff.mpr (show (a i).tag ≠ true from fun hi ↦ h ⟨i,hi⟩)
  simp [encode,noResult,ht]

end GroupOptimization.GeneralDeltaIP.Gain.Panel.Selection
