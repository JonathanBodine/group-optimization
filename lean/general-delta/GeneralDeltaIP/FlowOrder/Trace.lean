import GeneralDeltaIP.FlowOrder.Average

/-! # Timed visits and the short paths in a cell -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

structure Trace {n : ℕ} (d : Space n) where
  x : ℕ → Fin n
  t : ℕ → ℚ
  last : ℕ
  start : t 0 = 0
  cost : ∀ i j, i ≤ j → d.dist (x i) (x j) ≤ t j - t i

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}

namespace Trace
variable (T : Trace d)

theorem mono : Monotone T.t := fun i j h ↦ sub_nonneg.mp ((d.nn ..).trans (T.cost i j h))

theorem nonneg (i) : 0 ≤ T.t i := T.start ▸ T.mono (Nat.zero_le i)

def block (i) := ⌊32*T.t i⌋₊

theorem monotone : Monotone T.block := fun _ _ h ↦
  Nat.floor_mono (mul_le_mul_of_nonneg_left (T.mono h) (by norm_num))

def stream (A : Finset (Fin n)) (i : ℕ) :=
  (range (T.last+1)).filter fun j ↦ T.x j ∈ A ∧ T.block j = i

def Small (A : Finset (Fin n)) (a : ℚ) :=
  ∀ i j, j ∈ T.stream A i → ∀ l ∈ T.stream A i, T.t l - T.t j ≤ a

def Suffix (A R : Finset (Fin n)) :=
  ∀ i j, j ∈ T.stream A i → ∀ l ∈ T.stream A i, j ≤ l → T.x j ∈ R → T.x l ∈ R

def Initial (s : Finset ℕ) (B : Finset (Fin n)) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≤ j → T.x j ∈ B → T.x i ∈ B

def span (s : Finset ℕ) (e : Finset (ℕ × ℕ)) :=
  (∀ p ∈ e, p.1 ≤ p.2) ∧ ∀ B, (∀ p ∈ e, T.x p.2 ∈ B → T.x p.1 ∈ B) → T.Initial s B

theorem links (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ e : Finset (ℕ × ℕ), T.span s e ∧
      (∑ p ∈ e, (T.t p.2 - T.t p.1)) ≤ T.t (s.max' hs) - T.t (s.min' hs) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let x := s.min' hs
    let u := s.erase x
    have hx := s.min'_mem hs
    have split (j) (hj : j ∈ s) : j = x ∨ j ∈ u :=
      (eq_or_ne j x).imp_right fun h ↦ mem_erase.mpr ⟨h,hj⟩
    by_cases h : u.Nonempty
    · obtain ⟨e,⟨ord,init⟩,sum⟩ := ih u (erase_ssubset hx) h
      let y := u.min' h
      have hy : y ∈ u := u.min'_mem _
      have sub : u ⊆ s := erase_subset ..
      have le : x ≤ y := min'_le _ _ (sub hy)
      refine ⟨insert (x,y) e,⟨?_,?_⟩,?_⟩
      · simp only [forall_mem_insert]
        exact ⟨le,ord⟩
      · intro B hb i hi j hj lij bj
        have bu := init B fun p hp ↦ hb p (mem_insert_of_mem hp)
        rcases split j hj with rfl|uj
        · rwa [show i = x from le_antisymm lij (min'_le _ _ hi)]
        rcases split i hi with rfl|ui
        · exact hb (x,y) (mem_insert_self ..) (bu y hy j uj (min'_le _ _ uj) bj)
        exact bu i ui j uj lij bj
      have max := T.mono (show u.max' h ≤ s.max' hs from le_max' _ _ (sub (u.max'_mem _)))
      by_cases ins : (x,y) ∈ e
      · rw [insert_eq_of_mem ins]
        have := T.mono le
        dsimp [x,y] at *
        linarith
      rw [sum_insert ins]
      dsimp [x,y]
      linarith
    refine ⟨∅,⟨by simp,?_⟩,?_⟩
    · intro B _ i hi j hj _ bj
      have one (l) (hl : l ∈ s) := (split _ hl).resolve_right (fun hh ↦ h ⟨l,hh⟩)
      rwa [(one i hi).trans (one j hj).symm]
    rw [sum_empty]
    exact sub_nonneg.mpr (T.mono (min'_le _ _ (max'_mem _ _)))

end Trace

end GroupOptimization.GeneralDeltaIP.Flow.Orders
