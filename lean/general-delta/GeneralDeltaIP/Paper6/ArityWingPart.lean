import GeneralDeltaIP.Paper6.ArityCost

/-! # The compact signed triangle of a wing -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

variable {U : Wing w r} {b : Fin (w+1) → Flag s}

theorem good (hu : U.Valid) (b : Fin (w+1) → Flag s) : (part U b).Good := by
  refine ⟨?_,hu.2.2.connected⟩
  rcases U with ⟨p,k,d,T,A,e,f⟩
  have hl : Charts.Local T A := hu.2.2.localData
  cases hl with
  | none tu full =>
    simpa [part,channel,edge,show (fun _ : Fin s ↦ (0 : ℚ)) = 0 from rfl] using
      (Given.none (t := s) tu full)
  | one a tu full =>
    simp only [part]
    change Given T a 0 _ _
    simpa [edge,show (fun _ : Fin s ↦ (0 : ℚ)) = 0 from rfl] using
      (Given.edge a (fun j ↦ (link (b (f 0)) (b (f 1)) j : ℚ)) tu full)
  | two a d tu full => exact Given.pair a d _ _ tu full

theorem edge_simple (hb : Injective (site ∘ b)) (U : Wing w r) (k : ℕ) :
    Gain.Reading.Simple (edge U b k) := by
  unfold edge
  split
  · apply simple_link
    exact fun he ↦ congrArg b (hb he)
  exact Or.inl rfl

theorem closing_simple (hb : Injective (site ∘ b)) (U : Wing w r) :
    Gain.Reading.Simple (edge U b 0 + edge U b 1) := by
  by_cases h : 1 < U.d
  · have h0 : 0 < U.d := by omega
    let a : Fin U.d := ⟨0,h0⟩
    let c : Fin U.d := ⟨1,h⟩
    have adj : a.succ = c.castSucc := rfl
    have eq : edge U b 0 + edge U b 1 =
        link (b (U.sites a.castSucc)) (b (U.sites c.succ)) := by
      rw [edge,edge,dite_eq_left h0,dite_eq_left h]
      change (sign _ - sign (b (U.sites a.succ))) +
        (sign (b (U.sites c.castSucc)) - sign _) = _
      rw [adj,sub_add_sub_cancel]
      rfl
    rw [eq]
    exact simple_link _ _ fun he ↦ congrArg b (hb he)
  rw [show edge U b 1 = 0 from dite_eq_right h,add_zero]
  exact edge_simple hb U 0

theorem triangle_simple (hb : Injective (site ∘ b)) (U : Wing w r) (k : Fin 3) :
    Gain.Reading.Simple (triangle U b k) := by
  fin_cases k
  · exact edge_simple hb U 0
  · exact edge_simple hb U 1
  exact closing_simple hb U

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
