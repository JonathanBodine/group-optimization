import GeneralDeltaIP.Paper6.ArityWingPart

/-! # The expanded signed chart reads the successive site differences -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

variable {U : Wing w r} (b : Fin (w+1) → Flag s)

def injected (P : Part (Fin r) w s) := PortMinor.inject P.a P.b P.u P.v

theorem read_injected (P : Part (Fin r) w s) (x : Fin s → ℚ) (j : Fin r) :
    (x ᵥ* injected P) j = (x ⬝ᵥ P.u) * (P.a j : ℚ) + (x ⬝ᵥ P.v) * (P.b j : ℚ) := by
  simp only [injected,PortMinor.inject,vecMul,dotProduct,of_apply,mul_add,sum_add_distrib,
    Finset.sum_mul,mul_assoc]

theorem edge_price (x : Fin s → ℚ) (i : Fin U.d) :
    x ⬝ᵥ (fun j ↦ (edge U b i.val j : ℚ)) =
      price x (b (U.sites i.castSucc)) - price x (b (U.sites i.succ)) := by
  simp only [edge,dite_eq_left i.isLt]
  exact price_link x _ _

theorem read_part (hu : U.Valid) (x : Fin s → ℚ) :
    x ᵥ* injected (part U b) =
      (fun i : Fin U.d ↦ price x (b (U.sites i.castSucc)) -
        price x (b (U.sites i.succ))) ᵥ* rat U.A := by
  ext j
  rw [read_injected]
  rcases U with ⟨p,k,d,T,A,e,f⟩
  have h : d ≤ 2 := hu.1
  interval_cases d
  · simp [part,channel,vecMul,dotProduct]
  · have left := edge_price (U := (⟨p,k,1,T,A,e,f⟩ : Wing w r)) b x 0
    simp only [part,channel,Fin.val_zero] at *
    erw [left]
    simp [vecMul,dotProduct,rat]
  have left := edge_price (U := (⟨p,k,2,T,A,e,f⟩ : Wing w r)) b x 0
  have right := edge_price (U := (⟨p,k,2,T,A,e,f⟩ : Wing w r)) b x 1
  simp only [part,channel,Fin.val_zero,Fin.val_one] at *
  erw [left,right]
  simp [vecMul,dotProduct,rat,Fin.sum_univ_two]

theorem realizes (hu : U.Valid) (x : Fin s → ℚ) (y : Fin r → ℚ) :
    U.realizes (price x ∘ b) y ↔
      y - x ᵥ* injected (part U b) ∈ Cap.rowSpace U.T := by
  rw [read_part b hu]
  rfl

theorem free (hu : U.Valid) {x : Fin s → ℚ}
    (h : x ⬝ᵥ (part U b).u = 0 ∧ x ⬝ᵥ (part U b).v = 0) :
    U.realizes (price x ∘ b) 0 := by
  rw [realizes b hu]
  have hz : x ᵥ* injected (part U b) = 0 := by
    ext j
    simp [read_injected,h.1,h.2]
  simp [hz]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
