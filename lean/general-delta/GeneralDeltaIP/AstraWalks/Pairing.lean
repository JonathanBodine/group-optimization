import GeneralDeltaChallenges.AstraWalksCheap
import GroupOptimization.GroupConstrainedIP.Lemmas.PackingsAndVertexLengths

/-! # The residual pairing argument of Paper II for real masses -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Pairing

open Finset Graphic.Grid
open scoped Classical

variable {t : ℕ} (w : Fin t → ℝ) (R : Fin (t*t) → Prop)

/-- Scan the ordered pairs. Only pairs in the prescribed order with a common
lifted vertex are eligible. Each match removes the same amount at both ends. -/
def amount (x : Fin t → ℝ) (p : Fin (t*t)) : ℝ :=
  if R p then min (x (row p)) (x (col p)) else 0

def step (p : Fin (t*t)) (x : Fin t → ℝ) (i : Fin t) :=
  x i - (if i = row p then amount R x p else 0) -
    (if i = col p then amount R x p else 0)

def residual : ℕ → Fin t → ℝ
  | 0 => w
  | k+1 => if h : k < t*t then step R ⟨k,h⟩ (residual k) else residual k

def matched (p : Fin (t*t)) := amount R (residual w R p.val) p

def finalMass := residual w R (t*t)

theorem update (p : Fin (t*t)) :
    residual w R (p.val+1) = step R p (residual w R p.val) := by
  rw [residual,dite_eq_left p.isLt]

variable {w R}
structure Valid (w : Fin t → ℝ) (R : Fin (t*t) → Prop) : Prop where
  range : ∀ i, 0 ≤ w i ∧ w i ≤ 1
  ne : ∀ p, R p → row p ≠ col p

namespace Valid

variable (h : Valid w R)
include h

theorem bounds (k : ℕ) (i : Fin t) :
    0 ≤ residual w R k i := by
  induction k generalizing i with
  | zero => exact (h.range i).1
  | succ k ih =>
    rw [residual]
    split
    · rename_i hk
      let p : Fin (t*t) := ⟨k,hk⟩
      change 0 ≤ step R p (residual w R k) i
      have hl := ih i
      by_cases hr : R p
      · have ne := h.ne p hr
        by_cases a : i = row p
        · subst i
          simp [step,amount,hr,ne]
        by_cases b : i = col p
        · subst i
          simp [step,amount,hr,ne.symm]
        simpa [step,a,b] using hl
      simpa [step,amount,hr] using hl
    exact ih i

theorem nonneg (p : Fin (t*t)) : 0 ≤ matched w R p := by
  unfold matched amount
  split
  · exact le_min (h.bounds _ _) (h.bounds _ _)
  exact le_rfl

theorem down (i : Fin t) : Antitone (fun k ↦ residual w R k i) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [residual]
  split
  · rename_i hk
    have hm := h.nonneg ⟨k,hk⟩
    unfold step
    exact (sub_le_self _ (by split; exact hm; exact le_rfl)).trans
      (sub_le_self _ (by split; exact hm; exact le_rfl))
  exact le_rfl

theorem survives {i : Fin t} (hi : 0 < finalMass w R i) : 0 < w i :=
  hi.trans_le (h.down i (Nat.zero_le _))

theorem exhausted (p : Fin (t*t)) (hp : R p) :
    ¬ (0 < finalMass w R (row p) ∧ 0 < finalMass w R (col p)) := by
  rintro ⟨ha,hb⟩
  have a := ha.trans_le (h.down _ p.isLt)
  have b := hb.trans_le (h.down _ p.isLt)
  simp only [update,step,amount,ite_eq_left hp,ite_true,ite_eq_right (h.ne p hp),
    ite_eq_right (h.ne p hp).symm,sub_zero] at a b
  rcases le_total (residual w R p.val (row p)) (residual w R p.val (col p)) with he|he
  · rw [min_eq_left he,sub_self] at a
    exact lt_irrefl _ a
  rw [min_eq_right he,sub_self] at b
  exact lt_irrefl _ b

end Valid

/-- Charge a matched amount once to each of the two participating paths. -/
theorem account (w : Fin t → ℝ) (R : Fin (t*t) → Prop) (f : Fin t → ℝ) :
    ∑ p, matched w R p * (f (row p) + f (col p)) =
      ∑ i, (w i - finalMass w R i) * f i := by
  let F := fun k ↦ ∑ i, residual w R k i * f i
  calc
    _ = ∑ p : Fin (t*t), (F p.val - F (p.val+1)) := by
      apply sum_congr rfl
      intro p _
      simp only [F,update,step,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
      simp only [sum_ite_eq',mem_univ,ite_true,matched]
      ring
    _ = F 0 - F (t*t) := by rw [← sum_range_sub' F (t*t), ← Fin.sum_univ_eq_sum_range]
    _ = _ := by simp only [F,residual,finalMass,sub_mul,sum_sub_distrib]

end GroupOptimization.GeneralDeltaIP.AstraWalks.Pairing
