import GeneralDeltaIP.StableValue.Basic

/-! # Deleting vertices while preserving the maximum weight

After each deletion test, every optimum on the surviving vertices
contains all the survivors that have already been tested.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Recovery

open Finset

variable {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ)

def test (B : Finset (Fin n)) (i : Fin n) :=
  if alpha G (B.erase i) w = alpha G A w then B.erase i else B

def selection : ℕ → Finset (Fin n)
  | 0 => A
  | j+1 =>
    let B := selection j
    if h : j < n then test G A w B ⟨j,h⟩ else B

theorem selection_succ (i : Fin n) :
    selection G A w (i.val+1) = test G A w (selection G A w i.val) i := by
  rw [selection, dite_eq_left i.isLt]

theorem step (j : ℕ) :
    selection G A w (j+1) ⊆ selection G A w j ∧
    (alpha G (selection G A w j) w = alpha G A w →
      alpha G (selection G A w (j+1)) w = alpha G A w) := by
  rw [selection]
  by_cases hj : j < n
  · rw [dite_eq_left hj, test]
    split
    · next h => exact ⟨erase_subset _ _,fun _ ↦ h⟩
    exact ⟨Subset.rfl,id⟩
  rw [dite_eq_right hj]
  exact ⟨Subset.rfl,id⟩

theorem invariant (j : ℕ) :
    selection G A w j ⊆ A ∧ alpha G (selection G A w j) w = alpha G A w := by
  induction j with
  | zero => exact ⟨Subset.rfl,rfl⟩
  | succ j ih => exact ⟨(step G A w j).1.trans ih.1,(step G A w j).2 ih.2⟩

theorem selected : Optimum G A w (selection G A w n) := by
  have mono : Antitone (selection G A w) := antitone_nat_of_succ_le fun j ↦ (step G A w j).1
  obtain ⟨S,sub,ind,eq⟩ := attained G (selection G A w n) w
  obtain ⟨inside,same⟩ := invariant G A w n
  have value := eq.trans same
  have all : selection G A w n ⊆ S := by
    intro i hi
    by_contra miss
    have ss : S ⊆ (selection G A w i.val).erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun he ↦ miss (he ▸ hj),mono i.isLt.le (sub hj)⟩
    have yes : alpha G ((selection G A w i.val).erase i) w = alpha G A w := by
      obtain ⟨T,st,it,wt⟩ := attained G ((selection G A w i.val).erase i) w
      have bound := le_alpha (w := w)
        (st.trans ((erase_subset _ _).trans (invariant G A w i.val).1)) it
      exact le_antisymm (wt.symm.trans_le bound) (value.symm.trans_le (le_alpha ss ind))
    have kept := mono (show i.val + 1 ≤ n from i.isLt) hi
    rw [selection_succ, test, ite_eq_left yes] at kept
    exact notMem_erase _ _ kept
  rw [Subset.antisymm all sub]
  exact ⟨sub.trans inside,ind,value⟩

end GroupOptimization.GeneralDeltaIP.Stable.Recovery
