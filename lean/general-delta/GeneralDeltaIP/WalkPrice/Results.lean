import GeneralDeltaIP.WalkRows.Results
import GeneralDeltaIP.OddWalks.Basic

/-! # Every closed odd walk crosses the required price gap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

open Matrix WalkLP

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ} {Z : Solution V}

private theorem balance (h : (model G A w).Cert Z) (z : V) (u v : Node V) (e : arc G A u v) :
    Z.x (.inr (z,u)) - Z.x (.inr (z,v)) ≤ fares Z u.1 + fares Z v.1 := by
  have p := h.primal (.inr (z,u,v))
  change (((model G A w).A.map (RingHom.id ℤ)) *ᵥ Z.x) (.inr (z,u,v)) ≤ (Z.p : ℤ)*0 at p
  rw [step_row,ite_eq_left e,mul_zero,sub_nonpos] at p
  exact p

theorem physicalPrice (h : (model G A w).Cert Z) : Nonneg G A (fares Z) := by
  intro x hx y hy e
  have p : Z.x (.inr (x,(x,false))) - Z.x (.inr (x,(y,true))) ≤ fares Z x + fares Z y :=
    balance h x (x,false) (y,true) ⟨hx,hy,e,by simp⟩
  have q : Z.x (.inr (x,(y,true))) - Z.x (.inr (x,(x,false))) ≤ fares Z y + fares Z x :=
    balance h x (y,true) (x,false) ⟨hy,hx,G.sym e,by simp⟩
  linarith

theorem walkPrice (h : (model G A w).Cert Z) (z : V) {x y : V}
    {b : Bool} {n : ℕ} (path : Walk G A (fares Z) x y b n) (d : Bool) :
    Z.x (.inr (z,(x,d))) - Z.x (.inr (z,(y,b ^^ d))) ≤ n := by
  induction path generalizing d with
  | nil => cases d <;> simp
  | @step x v y b n hx e tail ih =>
    have step : Z.x (.inr (z,(x,d))) - Z.x (.inr (z,(v,!d))) ≤ fares Z x + fares Z v :=
      balance h z (x,d) (v,!d) ⟨hx,tail.start,e,by simp⟩
    have parity : (!b ^^ d) = (b ^^ !d) := by cases b <;> cases d <;> decide
    rw [parity,Nat.cast_add]
    have bound : fares Z x + fares Z v ≤ (length (fares Z) x v : ℤ) := by unfold length; omega
    linarith [ih (!d)]

theorem priceWitness : PriceWitness := by
  intro V _ G A w Z h
  refine ⟨physicalPrice h,?_⟩
  intro x n path
  have bound := walkPrice h x path false
  have gap := h.primal (.inl x)
  change (((model G A w).A.map (RingHom.id ℤ)) *ᵥ Z.x) (.inl x) ≤ (Z.p : ℤ)*(-2) at gap
  rw [root_row] at gap
  change Z.x (.inr (x,(x,false))) - Z.x (.inr (x,(x,true))) ≤ n at bound
  omega

end GroupOptimization.GeneralDeltaIP.Stable
