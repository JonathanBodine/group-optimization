import GeneralDeltaChallenges.Paper5Cube
import GeneralDeltaIP.PrimeBit.Results
import Mathlib.FieldTheory.Finite.Basic

/-! # Squarefree polynomials, absence polynomials, and products -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Finset PolyHit
open scoped Classical

open GroupOptimization.Positive.Local

variable {V K ι : Type} [Fintype V] [DecidableEq V] {d e : ℕ}

section Ring

variable [CommRing K] [Nontrivial K] {f g : Finset V → K}

theorem cubeLow (h : Degree d f) : Low univ d f := by
  obtain ⟨w,hw,he⟩ := h
  let l (i : V) (X : Finset V) : K := if {i} ⊆ X then 1 else 0
  let u (T : Finset V) (X : Finset V) := (∏ i ∈ T, l i X) * w T
  let s := univ.filter fun T : Finset V ↦ T.card ≤ d
  refine (Low.sum (a := u) (s := s) ?_).congr ?_
  · intro T ht
    have p : Low univ (T.card + 0) (u T) :=
      (Low.prod (a := l) (s := T) fun i _ ↦ Low.contains (P := {i}) (by simp)).mul
        (Low.const (w T))
    obtain ⟨P,deg,ev⟩ := p
    exact ⟨P,deg.trans (by simpa using (mem_filter.mp ht).2),ev⟩
  intro X _
  rw [he,evaluate_short hw]
  refine sum_congr rfl ?_
  intro T _
  by_cases sub : T ⊆ X
  · simp [u,sub,
      prod_eq_one (s := T) (f := fun i ↦ l i X) (fun i hi ↦ by simp [l,sub hi])]
  obtain ⟨i,hi,hx⟩ := not_subset.mp sub
  simp [u,sub,prod_eq_zero (f := fun j ↦ l j X) hi (show l i X = 0 by simp [l,hx])]

theorem cubeMul (a : Degree d f) (b : Degree e g) :
    Degree (d+e) (fun X ↦ f X * g X) :=
  degree_of_low ((cubeLow a).mul (cubeLow b))

theorem cubeProd {s : Finset ι} {a : ι → Finset V → K} (deg : ∀ i ∈ s, Degree d (a i)) :
    Degree (s.card*d) (fun X ↦ ∏ i ∈ s, a i X) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Degree.const 1
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact (cubeMul (deg i (by simp)) (ih (fun j hj ↦ deg j (by simp [hj])))).congr
      fun X ↦ (prod_insert (f := fun j ↦ a j X) hi).symm

theorem cubePow (a : Degree d f) (n : ℕ) : Degree (n*d) (fun X ↦ f X ^ n) := by
  simpa using cubeProd (a := fun (_ : Fin n) ↦ f) (s := univ) (fun i _ ↦ a)

end Ring

theorem cubeMatch {p : ℕ} [Fact p.Prime] {f : Finset V → ZMod p} (a : Degree d f)
    (t : ZMod p) : Degree ((p-1)*d) (fun X ↦ if f X = t then (1 : ZMod p) else 0) := by
  have h := cubePow (a.add (Degree.const (-t))) (p-1)
  refine ((Degree.const 1).add h.neg).congr ?_
  intro X
  simp only [← sub_eq_add_neg]
  by_cases e : f X = t
  · simp [e,show p-1 ≠ 0 from Nat.ne_of_gt (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)]
  rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr e)]
  simp [e]

end GroupOptimization.GeneralDeltaIP.Paper.S5
