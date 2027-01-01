import GeneralDeltaIP.Paper6.BalancePrices
import GeneralDeltaIP.FlowRepair.Basic

/-! # Recentring keys and clipping the shifted demands -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

namespace Task

variable (J : Task) (g : ℕ)

def radius := J.s * (3*J.width) + 1

def clip (r : ℕ) (x : ℤ) := max (-(r : ℤ)) (min x r)

def shifted (v : Fin J.n) :=
  clip J.radius (J.d v - total J.A J.T J.first v)

def short : Task :=
  ⟨J.n,J.s,J.L,J.A,J.menu g,J.shifted,J.live⟩

theorem short_size : (J.short g).size = J.size := rfl

theorem short_valid {p} (ord : J.L.m ≤ g) (ok : Valid J.A J.T p) :
    Valid (J.short g).A (J.short g).T p := by
  refine ⟨J.live,fun i ↦ J.menu_exchange g ord i (ok.exchange i),ok.separate,?_,ok.packed⟩
  intro j k e i
  change (J.T j).q i k - (J.T j).q (J.first j) k = 0
  exact sub_eq_zero.mpr ((ok.missing _ _ e i).trans (ok.missing _ _ e (J.first j)).symm)

theorem shifted_total (x : Pick J.T) :
    total J.A (J.menu g) x = total J.A J.T x - total J.A J.T J.first := by
  unfold Flow.Tables.total
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ Flow.Tables.Instance.emit_sub _ _ _

theorem pin_small {n} (x : Option (Stable.Clause.Literal (Fin n))) (i) :
    |Terminals.pin x i| ≤ 1 := by
  cases x with
  | none => simp [Terminals.pin]
  | some l => simp [Terminals.pin,Gain.Reading.unit,Stable.Box.act]; split_ifs <;> norm_num

theorem key_small {p} (ok : Valid J.A J.T p) (i a k) :
    |(J.menu g i).q a k| ≤ J.width := by
  refine (Compact.width (ok.exchange i) (J.first i) a k).trans ?_
  exact_mod_cast J.fits i

theorem total_small {p} (ok : Valid J.A J.T p) (x : Pick J.T) (v) :
    |total J.A (J.menu g) x v| < J.radius := by
  unfold Flow.Tables.total
  rw [Finset.sum_apply]
  have small (j) : |emit (J.A j) ((J.menu g j).q (x j)) v| ≤ 3 * (J.width : ℤ) := by
    rw [emit,Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have b (k) : |(((J.menu g j).q (x j) k) • Terminals.pin (J.A j k)) v| ≤ J.width := by
      rw [Pi.smul_apply,smul_eq_mul,abs_mul]
      simpa using mul_le_mul (J.key_small g ok j (x j) k) (pin_small (J.A j k) v)
        (abs_nonneg _) (Nat.cast_nonneg _)
    simpa using sum_le_sum (s := univ) fun k _ ↦ b k
  refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ small j)) ?_
  simp [radius]

theorem balance_iff {p} (ok : Valid J.A J.T p) (x : Pick J.T) :
    total J.A (J.menu g) x = J.shifted ↔ total J.A J.T x = J.d := by
  constructor
  · intro h
    funext v
    have q := abs_lt.mp (J.total_small g ok x v)
    have t := congrFun h v
    rw [shifted,clip] at t
    rw [shifted_total,Pi.sub_apply] at q t
    omega
  intro h
  funext v
  have q := abs_lt.mp (J.total_small g ok x v)
  rw [shifted_total,h,Pi.sub_apply] at q ⊢
  unfold shifted clip
  omega

theorem transfer {p} (ok : Valid J.A J.T p) {v} (h : (J.short g).reply v) : J.reply v := by
  obtain ⟨yes,x,rfl,feas,best⟩ := h
  refine ⟨yes,x,rfl,fun y ↦ ⟨(J.balance_iff g ok _).mp (feas y).1,(feas y).2⟩,?_⟩
  intro z hz eq
  obtain ⟨a,b⟩ := best z ((J.balance_iff g ok _).mpr hz) eq
  exact ⟨a,(J.comparison g x z).mp b⟩

end Task
end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
