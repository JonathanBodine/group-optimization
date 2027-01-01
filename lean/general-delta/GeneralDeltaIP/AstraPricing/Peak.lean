import GeneralDeltaIP.Paper1.PriceCode

/-! # Choosing a positive denominator at one elimination step -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace FM

variable {m k : ℕ}

structure Ratio where
  n : ℤ
  d : ℤ
  pos : 0 < d

def Ratio.val (r : Ratio) : ℚ := r.n / (r.d : ℚ)

variable (u w : Vec ℤ m)

def Wins (i : Fin m) : Prop :=
  0 < u i ∧ ∀ j, 0 < u j → w j * u i ≤ w i * u j

theorem winner (h : ∃ i, 0 < u i) : ∃ i, Wins u w i := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨s,hs,b⟩ := (univ.filter fun j ↦ 0 < u j).exists_max_image
    (fun j ↦ (w j : ℚ) / u j) ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  have pos := (mem_filter.mp hs).2
  refine ⟨s,pos,fun j hj ↦ ?_⟩
  have t := (div_le_div_iff₀ (by exact_mod_cast hj : (0:ℚ) < u j)
    (by exact_mod_cast pos : (0:ℚ) < u s)).mp (b j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  exact_mod_cast t

def ceilZero (u w : Vec ℤ m) : Ratio :=
  let h := winner ((Fin.cons (1:ℤ) u : Vec ℤ (m+1))) ((Fin.cons (0:ℤ) w : Vec ℤ (m+1))) ⟨0,by simp⟩
  ⟨(Fin.cons (0:ℤ) w : Vec ℤ (m+1)) (pick h), (Fin.cons (1:ℤ) u : Vec ℤ (m+1)) (pick h), (pick_spec h).1⟩

theorem best :
    0 ≤ (ceilZero u w).n ∧
    (∀ j, 0 < u j → w j * (ceilZero u w).d ≤ (ceilZero u w).n * u j) ∧
    ((ceilZero u w).n = 0 ∨
      ∃ j, (ceilZero u w).n = w j ∧ (ceilZero u w).d = u j) := by
  let h := winner ((Fin.cons (1:ℤ) u : Vec ℤ (m+1))) ((Fin.cons (0:ℤ) w : Vec ℤ (m+1))) ⟨0,by simp⟩
  have t := (pick_spec h).2
  refine ⟨?_,fun j hj ↦ ?_,?_⟩
  · simpa [ceilZero] using t 0 (by simp)
  · simpa [ceilZero] using t j.succ (by simpa using hj)
  change (Fin.cons (0:ℤ) w : Vec ℤ (m+1)) (pick h) = 0 ∨ ∃ j, (Fin.cons (0:ℤ) w : Vec ℤ (m+1)) (pick h) = w j ∧
    (Fin.cons (1:ℤ) u : Vec ℤ (m+1)) (pick h) = u j
  generalize pick h = a
  cases a using Fin.cases with
  | zero => simp
  | succ j => exact .inr ⟨j,by simp,by simp⟩

def Consistent : Prop :=
  (∀ i, u i = 0 → w i ≤ 0) ∧
  ∀ i j, 0 < u i → u j < 0 → -u j * w i + u i * w j ≤ 0

def between : Ratio :=
  let a := ceilZero u w
  let b := ceilZero (-u) w
  if a.n = 0 then ⟨-b.n,b.d,b.pos⟩ else a

theorem oneSide (h : Consistent u w) (ha : (ceilZero u w).n ≠ 0) (i : Fin m) :
    w i * (ceilZero u w).d ≤ (ceilZero u w).n * u i := by
  rcases lt_trichotomy 0 (u i) with t|t|t
  · exact (best u w).2.1 i t
  · rw [← t,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (h.1 i t.symm) (ceilZero u w).pos.le
  obtain ⟨j,e,f⟩ := (best u w).2.2.resolve_left ha
  have hj : 0 < u j := f ▸ (ceilZero u w).pos
  rw [e,f]
  linarith [h.2 j i hj t]

theorem fits (h : Consistent u w) (i : Fin m) :
    w i * (between u w).d ≤ (between u w).n * u i := by
  unfold between
  dsimp only
  split
  · rename_i ha
    have s : Consistent (-u) w := by
      refine ⟨fun j e ↦ h.1 j (by simpa using e),fun j l a b ↦ ?_⟩
      simp only [Pi.neg_apply,neg_neg,neg_pos,neg_lt_zero] at *
      linarith [h.2 l j b a]
    change w i * (ceilZero (-u) w).d ≤ -(ceilZero (-u) w).n * u i
    by_cases hb : (ceilZero (-u) w).n = 0
    · rw [hb,neg_zero,zero_mul]
      apply mul_nonpos_of_nonpos_of_nonneg _ (ceilZero _ _).pos.le
      rcases lt_trichotomy 0 (u i) with t|t|t
      · have hj := (best u w).2.1 i t
        rw [ha,zero_mul] at hj
        exact nonpos_of_mul_nonpos_left hj (ceilZero _ _).pos
      · exact h.1 i t.symm
      have hj := (best (-u) w).2.1 i (by simpa)
      rw [hb,zero_mul] at hj
      exact nonpos_of_mul_nonpos_left hj (ceilZero _ _).pos
    simpa [mul_neg,neg_mul] using oneSide (-u) w s hb i
  · exact oneSide u w h (by assumption) i

end FM

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
