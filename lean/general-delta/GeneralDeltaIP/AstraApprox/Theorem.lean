import GeneralDeltaIP.AstraApprox.Agreement
import GeneralDeltaIP.AstraApprox.Run
import GeneralDeltaIP.AstraApprox.Fixed

/-! # Theorem B. Binary polynomial construction and strongly polynomial specialization. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open TrimodularIP.Program TrimodularIP.Margin GroupConstrainedIP.Certificates Route


namespace Route

theorem sizes {x d b : ℕ} (h : d ≤ 2 * b) (k : x ≤ Hub.rate * d) :
    x ≤ (2 * cost) * b ∧ cost*d^2 ≤ ((2*cost)*b)^2 := by
  have pos : 0 < cost := by unfold cost; omega
  constructor
  · refine k.trans ((Nat.mul_le_mul (show Hub.rate ≤ cost by unfold cost;omega) h).trans ?_)
    exact le_of_eq (by ring)
  have hb := Nat.pow_le_pow_left h 2
  calc
    _ ≤ cost^2 * (2*b)^2 := Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) hb
    _ = _ := by ring

theorem nil {n : ℕ} (hn : n = 0) (L : Rational n) (out : Fin n → Value) :
    Factors out id 0 L := by
  subst n
  exact .empty L

theorem correct (u : Request) :
    u.accept (2 * cost) (.vec u.n (atLabel u)) := by
  have h : ∃ R q, q ≤ Hub.rate * defect u.L u.V ∧ Factors (atLabel u) id q R ∧
      codimSum u.L R ≤ cost * defect u.L u.V^2 := by
    rcases Nat.eq_zero_or_pos u.n with hn | hn
    · exact ⟨_,0,Nat.zero_le _,nil hn u.L _,by simp⟩
    have eq := finish (u := u) (s := Position.root hn) (out := atLabel u)
      (Nat.le_refl u.n) (fun _ ↦ rfl)
    rw [Position.minor_root,Position.minor_root] at eq
    exact eq
  obtain ⟨R,q,b,f,d⟩ := h
  have bd : defect u.L u.V ≤ 2 * beta u.L u.V := by
    unfold defect beta
    have := codimSum_le_twice_distance (modTwo u.L) u.V
    omega
  obtain ⟨hq,hd⟩ := sizes bd b
  obtain ⟨cap,dyadic⟩ := bounds f
  exact ⟨R,q,_,(distance_le_codimSum _ _).trans (d.trans hd),
    cap.trans (Nat.pow_le_pow_right (by decide) hq),dyadic,hq,f,rfl⟩

end Route

theorem approximation : Approximation := by
  refine ⟨2*cost,by unfold cost; omega,Fixed.strong ?_⟩
  exact bitRun_iff.mpr (array.result correct)

end GroupOptimization.GeneralDeltaIP.Astra.Approx
