import GeneralDeltaIP.AstraHost.Step

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Termination and cumulative bounds -/

variable {m d n e : ℕ}

def fill (e : ℕ) (x : Fin n → ℚ) : Fin e → ℚ := fun i ↦ if h : i.val < n then x ⟨_,h⟩ else 0

theorem fill_self (x : Fin n → ℚ) : fill n x = x := by
  ext i
  simp [fill]

theorem fill_pad (x : Fin n → ℚ) (h : n ≤ e) (a : ℕ) :
    fill (e+a) x = pad a (fill e x) := by
  ext i
  induction i using Fin.addCases with
  | left i => simp [fill,pad]
  | right i =>
    have ne : ¬e + i.val < n := by omega
    simp [fill,pad,ne]

theorem Stage.transfer_fill (S : Stage) (x : Fin n → ℚ) (h : n ≤ S.C.e) (ξ) :
    S.next.rel (fill S.next.e x) ξ ↔ S.C.rel (fill S.C.e x) ξ := by
  change S.next.rel (fill (S.C.e + S.Yᶜ.card) x) ξ ↔ _
  rw [fill_pad x h]
  exact S.transfer _ _

namespace Round

variable (r : Round m)

theorem preserve (x : Fin n → ℚ) (h : n ≤ r.C.e) (ξ) :
    r.advance.C.rel (fill r.advance.C.e x) ξ ↔ r.C.rel (fill r.C.e x) ξ := by
  rw [advance]
  by_cases u : r.k ≤ 2
  · rw [dite_eq_left u]
    exact (r.stage u).transfer_fill x h ξ
  rw [dite_eq_right u]

def iter : ℕ → Round m
  | 0 => r
  | i+1 => (iter i).advance

theorem live (h : ¬ Earlier r.advance.A 3) :
    ¬Earlier r.A 3 ∧ r.advance.C.d < r.C.d := by
  have p := r.shrinks.1.resolve_right (fun a ↦ h (by rw [a.1]; exact a.2))
  refine ⟨fun g ↦ ?_,p⟩
  have z : ¬ r.k ≤ 2 := fun e ↦ g r.k (by omega) _ (r.found e)
  rw [advance,dite_eq_right z] at p
  exact (lt_irrefl _ p)

theorem finite (i) (h : ¬ Earlier (r.iter i).A 3) : (r.iter i).C.d + i ≤ r.C.d := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have ⟨a,b⟩ := (r.iter i).live h
    rw [iter]
    have := ih a
    omega

theorem reached : Earlier (r.iter r.C.d).A 3 := by
  by_contra h
  have p := r.finite _ h
  have g := (r.iter r.C.d).C.toBoard.pos
  omega

end Round

end GroupOptimization.GeneralDeltaIP.Astra.Host
