import GeneralDeltaIP.FlowAnchor.Exchange

/-! # An integral scale preserving every strict total comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type}
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

theorem Quoted.le (h : Quoted A T d x q) (i : Fin s) (j : Fin (T i).size)
    (eq : (T i).q j = (T i).q (x i)) : (T i).c (x i) ≤ (T i).c j := by
  let y : Pick T := Function.update x i j
  have bal : total A T y = d := by
    rw [← h.feasible]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases e : k = i
    · subst k
      simp [y,eq]
    simp [y,e]
  have best := h.best y bal
  unfold cost at best
  have rr : ∑ k ∈ univ.erase i, (T k).c (y k) = ∑ k ∈ univ.erase i, (T k).c (x k) :=
    sum_congr rfl fun k hk ↦ by simp [y,(mem_erase.mp hk).1]
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun k ↦ (T k).c (y k)) (mem_univ i),rr,add_le_add_iff_right] at best
  simpa [y] using best

theorem travel_nonneg (u v : Triple) : 0 ≤ travel u v :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem travel_eq {u v : Triple} (h : travel u v = 0) : v = u := by
  funext k
  have bd := single_le_sum (f := fun k ↦ |v k - u k|) (fun _ _ ↦ abs_nonneg _) (mem_univ k)
  exact sub_eq_zero.mp (abs_eq_zero.mp ((bd.trans_eq h).antisymm (abs_nonneg _)))

theorem spread_nn (T : Fin s → Menu G) (x : Pick T) : 0 ≤ spread T x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ travel_nonneg _ _

def distance (T : Fin s → Menu G) (x y : Pick T) :=
  ∑ i, travel ((T i).q (x i)) ((T i).q (y i))

theorem distance_bounds (T : Fin s → Menu G) (x y : Pick T) :
    0 ≤ distance T x y ∧ distance T x y ≤ spread T x :=
  ⟨sum_nonneg fun _ _ ↦ travel_nonneg _ _,
    sum_le_sum fun i _ ↦ single_le_sum (f := fun j ↦ travel ((T i).q (x i)) ((T i).q j))
      (fun _ _ ↦ travel_nonneg _ _) (mem_univ (y i))⟩

theorem tilt_cost (T : Fin s → Menu G) (x y : Pick T) :
    cost (tilted T x) y = (spread T x + 1) * cost T y + distance T x y := by
  simp [tilted,recost,cost,distance,sum_add_distrib,mul_sum]

theorem order_cost (T : Fin s → Menu G) (x y z : Pick T)
    (le : cost (tilted T x) y ≤ cost (tilted T x) z) : cost T y ≤ cost T z := by
  by_contra! gt
  have p := spread_nn T x
  have m := mul_le_mul_of_nonneg_left (show cost T z + 1 ≤ cost T y by omega)
    (show 0 ≤ spread T x + 1 by omega)
  rw [tilt_cost,tilt_cost] at le
  linarith [(distance_bounds T x y).1,(distance_bounds T x z).2]

theorem aligned {z : Pick T} (h : Quoted A T d x q) (hz : total A T z = d)
    (le : cost (tilted T x) z ≤ cost (tilted T x) x) (i : Fin s) :
    (T i).q (z i) = (T i).q (x i) := by
  have m := mul_le_mul_of_nonneg_left (h.best z hz)
    (show 0 ≤ spread T x + 1 by have := spread_nn T x; omega)
  rw [tilt_cost,tilt_cost,show distance T x x = 0 by simp [distance,travel]] at le
  have zero : distance T x z ≤ 0 := by omega
  have lo := single_le_sum (f := fun i ↦ travel ((T i).q (x i)) ((T i).q (z i)))
    (fun _ _ ↦ travel_nonneg _ _) (mem_univ i)
  exact travel_eq ((lo.trans zero).antisymm (travel_nonneg _ _))

theorem tiltSeparates : TiltSeparates := by
  intro n s G _ A T d x z u q hu hq
  constructor
  · intro y h le
    have best := hq.best x hu.feasible
    have eq (i) : (T i).q (y i) = (T i).q (z i) :=
      (aligned hu h (le.trans best) i).trans (aligned hu hq.feasible best i).symm
    have weak (i) : ((tilted T x) i).c (z i) ≤ ((tilted T x) i).c (y i) :=
      hq.le i _ (eq i)
    refine fun i ↦ ⟨eq i,le_antisymm (le_of_not_gt fun gt ↦ le.not_gt ?_) (weak i)⟩
    exact sum_lt_sum (fun j _ ↦ weak j) ⟨i,mem_univ i,gt⟩
  rintro a yes y ⟨feas,best⟩
  refine ⟨feas,fun w hw hm ↦ ?_⟩
  obtain ⟨yes,le⟩ := best w hw hm
  exact ⟨yes,order_cost T x y w le⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables
