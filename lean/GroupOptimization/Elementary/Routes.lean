module

public import GroupOptimization.Elementary.Contacts
public import GroupOptimization.Statements.BrambleWall
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A closed majorant for disjoint routes

Use (t−1)! times a fixed power instead of iterating the existential
choice of an intersection bound at each of t steps. This is elementary
in the number of routes as well as in the contact parameters.
-/

@[expose] public section

namespace GroupOptimization.Elementary

open LinkageWall BrambleWall
open scoped Classical

def budget (z K : ℕ) := (4*z+2)*(1+K*4^z)

def routes (z K t : ℕ) := budget z K ^ (t-1) * (t-1).factorial

theorem routes_pos (z K t : ℕ) : 0 < routes z K t := by
  unfold routes budget
  exact Nat.mul_pos (pow_pos (by positivity) _) (Nat.factorial_pos _)

theorem route_step (z K t : ℕ) (h : 1 ≤ t) :
    routes z K (t+1) = t * ((4*z+2)*routes z K t) * (1+K*4^z) := by
  cases t with
  | zero => omega
  | succ t =>
    simp only [routes, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ, budget]
    ring

theorem half (z K p : ℕ) : intersectionBound z K p (1/2) = K*p*4^z := by
  unfold intersectionBound
  rw [show (2:ℝ)/(1/2) = 4 by norm_num, ← Nat.cast_ofNat (n := 4),
    ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem thresholds (z K : ℕ) : RouteThresholds z K (routes z K) := by
  refine ⟨by simp [routes], fun t ht ↦ ?_⟩
  let p := (4*z+2)*routes z K t
  have hr := routes_pos z K t
  have hp : 4*z+2 ≤ p := Nat.le_mul_of_pos_right _ hr
  have h2 : 2 * routes z K t ≤ p := Nat.mul_le_mul_right _ (by omega)
  have hm : p ≤ t*p := Nat.le_mul_of_pos_left _ ht
  refine ⟨p, max_le (by omega) h2, ?_⟩
  rw [route_step z K t ht, half, mul_add, mul_one]
  refine max_le (hm.trans (Nat.le_add_right ..)) (Nat.add_le_add (by omega : 1 ≤ t*p) ?_)
  change t * (K * p * 4^z) ≤ t * p * (K * 4^z)
  exact le_of_eq (by ring)

theorem intersection (z K p v : ℕ) :
    intersectionBound z K p (1/(2*(v:ℝ))) = K*p*(4*v)^z := by
  have div : (2:ℝ)/(1/(2*(v:ℝ))) = ((4*v:ℕ):ℝ) := by
    rw [div_div_eq_mul_div, div_one]
    push_cast
    ring
  unfold intersectionBound
  rw [div, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem vertex_count (q : ℕ) : Fintype.card (WallVert q) ≤ q * (2*q) * 2 := by
  have h (x : Fin q × Fin (2*q)) : Fintype.card (Fin (lastHalf x.1 + 1)) ≤ 2 := by
    rw [Fintype.card_fin]
    unfold lastHalf
    split <;> decide
  unfold WallVert
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)).trans (by simp)

theorem arc_count (q : ℕ) : Fintype.card (WallArc q) ≤
    Fintype.card (WallVert q) * Fintype.card (WallVert q) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_subtype_le ..

namespace Small

variable {α : Type*} {s x y t p : α → ℕ}

theorem routes (hz : Small s x) (hk : Small s y) (ht : Small s t) :
    Small s (fun i ↦ Elementary.routes (x i) (y i) (t i)) := by
  have b := (((const 4).mul hz).add (const 2)).mul ((const 1).add (hk.mul ((const 4).pow hz)))
  have r := ht.sub (fun _ ↦ 1)
  exact (b.pow r).mul r.factorial

theorem intersection (hz : Small s x) (hk : Small s y) (hp : Small s p) (ht : Small s t) :
    Small s (fun i ↦ intersectionBound (x i) (y i) (p i) (1 / (2*(t i:ℝ)))) := by
  simp only [Elementary.intersection]
  exact (hk.mul hp).mul (((const 4).mul ht).pow hz)

theorem vertices (h : Small s x) : Small s (fun i ↦ Fintype.card (WallVert (x i))) :=
  ((h.mul ((const 2).mul h)).mul (.const 2)).mono fun _ ↦ vertex_count _

theorem arcs (h : Small s x) : Small s (fun i ↦ Fintype.card (WallArc (x i))) :=
  (h.vertices.mul h.vertices).mono fun _ ↦ arc_count _

end Small
end GroupOptimization.Elementary
