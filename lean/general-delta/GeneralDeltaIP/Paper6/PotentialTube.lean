import GeneralDeltaIP.Paper6.PotentialPanel

/-! # Interpreting a tension interval, with either a signed head or ground -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n : ℕ}

structure Tube (n : ℕ) where
  u : Fin n
  v : Site n
  l : ℤ
  h : ℤ
  c : ℤ

namespace Tube

variable (a : Tube n) (K : ℕ)

def rev (i : Literal (Fin n)) : Literal (Fin n) := (i.1,!i.2)

def row : Panel n where
  unary i := if i = (a.u,false) ∧ a.v = none then a.h
    else if i = (a.u,true) ∧ a.v = none then -a.l else K
  pair i j := if i = (a.u,false) ∧ a.v = some j then a.h
    else if i = (a.u,true) ∧ a.v = some (rev j) then -a.l else 2*K
  profit i := (if i = a.u then a.c else 0) -
    ((if a.v = some (i,true) then a.c else 0) - (if a.v = some (i,false) then a.c else 0))

def grad (x : Fin n → ℤ) := value x a.v - x a.u

def sound := ∀ j, a.v = some j → a.u ≠ j.1

theorem negated (x : Fin n → ℤ) (i : Literal (Fin n)) : atLit x (rev i) = -atLit x i := by
  cases h : i.2 <;> simp [rev,atLit,act,h]

theorem row_ok (h : a.sound) {x : Fin n → ℤ} (b : Panel.within K x) :
    (a.row K).ok x ↔ a.l ≤ a.grad x ∧ a.grad x ≤ a.h := by
  constructor
  · intro y
    cases e : a.v with
    | none =>
      have up := y.1 (a.u,false)
      have lo := y.1 (a.u,true)
      simp [row,atLit,act,e,grad,value] at up lo ⊢
      omega
    | some j =>
      have up := y.2 (a.u,false) j (h j e)
      have lo := y.2 (a.u,true) (rev j) (h j e)
      have rr : rev (rev j) = j := by simp [rev]
      simp [row,e,rr] at up lo
      rw [negated] at lo
      change -x a.u + atLit x j ≤ _ at up
      change x a.u + -atLit x j ≤ _ at lo
      rw [grad,e,value]
      omega
  intro y
  unfold grad at y
  constructor
  · intro i
    simp only [row]
    split_ifs with p q
    · rw [p.1]
      rw [p.2,value] at y
      change -x a.u ≤ _
      omega
    · rw [q.1]
      rw [q.2,value] at y
      change x a.u ≤ _
      omega
    exact b i
  intro i j _
  simp only [row]
  split_ifs with p q
  · rw [p.1]
    rw [p.2,value] at y
    change -x a.u + _ ≤ _
    omega
  · rw [q.1]
    rw [q.2,value,negated] at y
    change x a.u + _ ≤ _
    omega
  have := b i
  have := b j
  omega

theorem row_colors {S : Finset (Fin n)} {b : Fin n → Bool}
    (h : ∀ j, a.v = some j → a.u ∈ S → j.1 ∈ S → b a.u = (b j.1 == j.2)) :
    (a.row K).colors K S b := by
  intro i j hi hj _ eq
  simp only [row]
  split_ifs with p q
  · rw [p.1] at hi eq
    rw [show (a.u,false).1 = a.u from rfl,h j p.2 hi hj] at eq
    cases e : (b j.1 == j.2) <;> simp [e] at eq
  · rw [q.1] at hi eq
    rw [show (a.u,true).1 = a.u from rfl,h (rev j) q.2 hi hj] at eq
    cases e : j.2 <;> cases f : b j.1 <;> simp [rev,e,f] at eq
  exact le_rfl

theorem row_pay (x : Fin n → ℤ) : (a.row K).pay x = -(a.c * a.grad x) := by
  cases h : a.v with
  | none =>
    simp [row,Panel.pay,dotProduct,grad,h,value,ite_mul]
  | some j =>
    obtain ⟨v,t⟩ := j
    cases t <;> simp [row,Panel.pay,dotProduct,grad,h,value,atLit,act,sub_mul,add_mul,
      ite_mul,sum_sub_distrib,sum_add_distrib] <;>
      ring

end Tube

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
