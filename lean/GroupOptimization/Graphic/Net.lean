module

public import GroupOptimization.Statements.Polyhedra

/-!
# Directed flow and vertex prices

Send one value to the designated vertex for each arc or terminal.
Net flow is positive at the tail. All sums are over indices, so
parallel arcs and repeated terminals contribute with multiplicity.
-/

@[expose] public section

namespace GroupOptimization.Graphic

open Finset Matrix

variable {V E A : Type*} [DecidableEq V] [Fintype E] [AddCommGroup A]

def send (v : E → V) : (E → A) →+ (V → A) where
  toFun x u := ∑ i, if v i = u then x i else 0
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [ite_add_ite,← sum_add_distrib]

theorem send_apply (v : E → V) (x : E → A) (u : V) :
    send v x u = ∑ i, if v i = u then x i else 0 := rfl

def boundary (a b : E → V) : (E → A) →+ (V → A) := send a - send b

theorem boundary_apply (a b : E → V) (x : E → A) (u : V) :
    boundary a b x u = send a x u - send b x u := rfl

variable {R : Type*} [CommRing R]

theorem send_dot [Fintype V] (v : E → V) (x : E → R) (p : V → R) :
    p ⬝ᵥ send v x = ∑ i, p (v i) * x i := by
  simp only [dotProduct,send_apply,mul_sum]
  rw [sum_comm]
  simp [mul_ite]

theorem boundary_dot [Fintype V] (a b : E → V) (x : E → R) (p : V → R) :
    p ⬝ᵥ boundary a b x = ∑ i, (p (a i) - p (b i)) * x i := by
  rw [boundary,AddMonoidHom.sub_apply,dotProduct_sub,send_dot,send_dot]
  simp only [sub_mul,sum_sub_distrib]

theorem send_int (v : E → V) (x : E → ℤ) (u : V) :
    ((send v x u : ℤ) : R) = send v (fun i ↦ (x i : R)) u := by
  simp [send_apply]

theorem boundary_int (a b : E → V) (x : E → ℤ) (u : V) :
    ((boundary a b x u : ℤ) : R) = boundary a b (fun i ↦ (x i : R)) u := by
  rw [boundary_apply,boundary_apply,Int.cast_sub,send_int,send_int]

variable {n e : ℕ}

/-- Reverse the endpoints for the sign convention of Polyhedra. -/
def incidence (a b : Fin e → Fin n) : Polyhedra.Mat ℤ n e :=
  Polyhedra.Digraph.incidence ⟨b,a⟩

end GroupOptimization.Graphic
