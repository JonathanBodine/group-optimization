import GeneralDeltaChallenges.BoxPricing
import GeneralDeltaIP.OptionalLP.Results

/-! # A rectangular LP for signed boxes

Use a row for every ordered pair of literals. If they lie over the same
coordinate, impose the doubled unary bound and the half bound together.
For distinct coordinates the omitted edges are redundant by the box cap.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Clause (Literal)
open Matrix FiniteLP

namespace BoxLP

variable {n : ℕ}

def rows (n : ℕ) := (Numbering.fin n).node.prod (Numbering.fin n).node

def coeff (i : Literal (Fin n)) (k : Fin n) : ℤ :=
  if i.1 = k then act i.2 1 else 0

def entry (i j : Literal (Fin n)) (k : Fin n) : ℤ :=
  coeff i k + (if i.1 = j.1 then coeff i k else coeff j k)

def rhs (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (i j : Literal (Fin n)) : ℤ :=
  if i.1 = j.1 then min (2 * C.upper i) (d i) else C.bound i j

variable (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)

def model : Problem (Fin (rows n).n) (Fin n) where
  A := Matrix.of fun r ↦ let p := (rows n).e r; entry p.1 p.2
  b := fun r ↦ let p := (rows n).e r; rhs C d p.1 p.2
  c := w

theorem small : (model C d w).Small 2 := by
  intro r k
  have range (i : Literal (Fin n)) : -1 ≤ coeff i k ∧ coeff i k ≤ 1 := by
    unfold coeff act
    split_ifs <;> norm_num
  let p := (rows n).e r
  change (entry p.1 p.2 k).natAbs.size ≤ 2
  apply Nat.size_le.mpr
  have := range p.1
  have := range p.2
  unfold entry
  split <;> omega

private theorem eval_one (z : Fin n → ℚ) (i : Literal (Fin n)) :
    ∑ k, (coeff i k : ℚ) * z k = atLit z i := by
  rcases i with ⟨j,b⟩
  rw [Finset.sum_eq_single j]
  · cases b <;> simp [coeff, atLit, act]
  · intro k _ ne
    simp [coeff, ne.symm]
  simp

theorem eval (z : Fin n → ℚ) (r : Fin (rows n).n) :
    ((model C d w).A.map (Int.castRingHom ℚ) *ᵥ z) r =
      let p := (rows n).e r
      if p.1.1 = p.2.1 then 2 * atLit z p.1 else atLit z p.1 + atLit z p.2 := by
  let p := (rows n).e r
  change (∑ k, (entry p.1 p.2 k : ℚ) * z k) = _
  by_cases h : p.1.1 = p.2.1 <;>
    simp only [entry, show (rows n).e r = p from rfl, h, ↓reduceIte, Int.cast_add,
      add_mul, Finset.sum_add_distrib, eval_one, two_mul]

theorem noRay : (model C d w).noRay := by
  intro z hz
  have le (i : Literal (Fin n)) : 2 * atLit z i ≤ 0 := by
    have h := hz ((rows n).e.symm (i,i))
    rw [eval] at h
    simpa using h
  have zero : z = 0 := by
    funext k
    have a : 2 * z k ≤ 0 := le (k,true)
    have b : 2 * -z k ≤ 0 := le (k,false)
    change z k = 0
    linarith
  rw [zero, dotProduct_zero]

theorem feasible (z : Fin n → ℚ) : (model C d w).holds z ↔ region C d z := by
  constructor
  · intro h
    have unary (i : Literal (Fin n)) :
        2 * atLit z i ≤ 2 * (C.upper i : ℚ) ∧ 2 * atLit z i ≤ (d i : ℚ) := by
      have a := h ((rows n).e.symm (i,i))
      rw [eval] at a
      simpa [model, rhs, le_min_iff] using a
    refine ⟨fun i ↦ by linarith [(unary i).1], ?_, fun i ↦ (unary i).2⟩
    intro i j e
    have a := h ((rows n).e.symm (i,j))
    rw [eval] at a
    simpa [model, rhs, e.1] using a
  intro h r
  rw [eval]
  let p := (rows n).e r
  change (if p.1.1 = p.2.1 then 2 * atLit z p.1 else atLit z p.1 + atLit z p.2) ≤
    (rhs C d p.1 p.2 : ℚ)
  unfold rhs
  split
  · simp only [Int.cast_min, Int.cast_mul, Int.cast_ofNat, le_min_iff]
    exact ⟨by linarith [h.1 p.1], h.2.2 p.1⟩
  next ne =>
    by_cases low : C.bound p.1 p.2 < 2 * (C.k : ℤ)
    · exact h.2.1 _ _ ⟨ne,low⟩
    have cap (i) : atLit z i ≤ (C.k : ℚ) := (h.1 i).trans (by exact_mod_cast C.box i)
    have hi : 2 * (C.k : ℚ) ≤ (C.bound p.1 p.2 : ℚ) := by exact_mod_cast le_of_not_gt low
    linarith [cap p.1, cap p.2]

theorem decode (z : Fin n → ℚ) (h : (model C d w).maximizes z) : best C d w z :=
  ⟨(feasible C d w z).mp h.1, fun y hy ↦ h.2 y ((feasible C d w y).mpr hy)⟩

end BoxLP

open BoxLP

theorem bestExists {n : ℕ} (C : System (Fin n)) (d : Literal (Fin n) → ℤ) (w : Fin n → ℤ)
    (h : ∃ x, region C d x) : ∃ z, best C d w z := by
  obtain ⟨q,a,b,run⟩ := FiniteLP.optional 2
  obtain ⟨_,_,_,_,_,_,p,x,_,opt,_⟩ := run (model C d w) (small C d w) (noRay C d w)
  obtain ⟨z,hz⟩ := h
  exact ⟨_, decode C d w _ (opt ⟨z, (BoxLP.feasible C d w z).mpr hz⟩)⟩

end GroupOptimization.GeneralDeltaIP.Stable.Box
