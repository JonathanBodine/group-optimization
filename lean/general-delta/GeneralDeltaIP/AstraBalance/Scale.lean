import GeneralDeltaChallenges.AstraBalance
import GeneralDeltaIP.AstraBalance.Charges
import GeneralDeltaIP.Paper6.BalanceSolver

/-! # Uniformly rescaling all table costs without the hidden denominator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Balance

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset FlowPrivate Terminals Flow.Tables

open Paper.S6.Compact
open Paper.S6.Balance (Task)

def scaled (J : Task) (g : ℕ) : Task :=
  ⟨J.n,J.s,J.L,J.A,fun i ↦ scale (J.T i) (J.scale g),J.d,J.live⟩

theorem suitable {J : Input} {p g : ℕ} (h : J.suitable p g) (t : J.live) :
    (scaled (J.task t) g).Suitable p g := by
  obtain ⟨ord,e,b,a,v⟩ := h t
  refine ⟨ord,fun i ↦ uniform (e i) ?_ ?_,b,a,v⟩
  · have l := (J.task t).fits i
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _
  change Fintype.card J.L.G ≤ g
  rw [← Fintype.card_congr J.L.e,Fintype.card_fin]
  exact ord

theorem recover {J : Task} {g : ℕ} {v : Value} (h : (scaled J g).reply v) : J.reply v := by
  obtain ⟨yes,x,rfl,b,c⟩ := h
  refine ⟨yes,x,rfl,b,fun y h₁ h₂ ↦ ?_⟩
  obtain ⟨a,e⟩ := c y h₁ h₂
  have cost_eq (w : Pick J.T) : cost (scaled J g).T w = (J.scale g : ℤ) * cost J.T w := by
    simp only [cost,scaled,scale,Finset.mul_sum]
    rfl
  have l := (cost_eq x).symm.trans_le (e.trans_eq (cost_eq y))
  have pos : (0 : ℤ) < J.scale g := by exact_mod_cast dilation_pos (27*g) J.cap
  exact ⟨a,(mul_le_mul_iff_right₀ pos).mp l⟩

theorem scaleCode {Ω : Type} {E : Env Ω} {J : Ω → Task} (g : ℕ)
    (a : SP E (fun i ↦ (J i).input)) : SP E (fun i ↦ (scaled (J i) g).input) := by
  have u := a.snd.snd.snd.fst
  have d := Paper.S6.Balance.dilationCode (27*g) (Paper.S6.Balance.capCode (J := J) u)
  have b : SP E (fun i ↦ menus (scaled (J i) g).T (J i).L.e) := by
    refine u.len.vec fun _ l j ↦ ?_
    have x := (u.pull l).get (i := fun i ↦ i.2) j
    refine x.len.vec fun _ r k ↦ ?_
    have y := (x.pull r).get (i := fun i ↦ i.2) k
    exact (y.fst.both (y.snd.fst.both ((d.pull (r.trans l)).mulQ y.snd.snd))).congr
      fun _ ↦ by simp [scaled,scale,Task.scale]
  exact a.fst.both (a.snd.fst.both (a.snd.snd.fst.both (b.both a.snd.snd.snd.snd)))

end GroupOptimization.GeneralDeltaIP.Astra.Balance
