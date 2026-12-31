import GeneralDeltaIP.FlowAtlas.Scale

/-! # Charging closed walks and controlling the total toll -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

open GroupConstrainedIP FlowPrivate Terminals ResiduePatterns Stable
open Terrain.Sorted.Farm

variable {G : Type} [AddCommGroup G] {g r n m : ℕ} {J : Instance G}

variable (R : J.Roots (Fin m)) (H : AddSubgroup G) {h : ℕ} (d : Fin h ≃ G ⧸ H)
  (y : Gain.Price (number J.n).n) (t : ℤ) (U C : ℕ)

omit [AddCommGroup G] in
theorem paid (P : ℕ) (nn : ∀ v, 0 ≤ y.num v) (bound : ∑ v, y.num v ≤ ↑P * y.den) :
    ∑ v, toll y v ≤ P := by
  have pos : 0 < (y.den : ℚ) := by exact_mod_cast y.pos
  have a (v) : toll y v = (y.num v : ℚ) / y.den :=
    abs_of_nonneg (div_nonneg (by exact_mod_cast nn v) pos.le)
  simp_rw [a]
  rw [← Finset.sum_div,div_le_iff₀ pos]
  exact_mod_cast bound

def raw (k : Id m) : ℚ :=
  (bill R U C k : ℚ) / t + toll y (stop R k) + toll y (mirror (start R k))

theorem raw_bound (pos : 0 < t) (l : List (Id m)) :
    (((l.map fun k ↦ bill R U C k * y.den + t * y.num (stop R k)).sum : ℤ) : ℚ) ≤
      ((t : ℚ) * y.den) * (l.map (raw R y t U C)).sum := by
  have ht : 0 < (t : ℚ) := by exact_mod_cast pos
  have hd : 0 < (y.den : ℚ) := by exact_mod_cast y.pos
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]
    rw [mul_add]
    refine add_le_add ?_ (by simpa using ih)
    have le := add_le_add_right (le_abs_self ((y.num (stop R k) : ℚ) / y.den))
      ((bill R U C k : ℚ) / t)
    have aux : (bill R U C k : ℚ) / t + (y.num (stop R k) : ℚ) / y.den ≤ raw R y t U C k :=
      le.trans (le_add_of_nonneg_right (abs_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_left aux (by positivity : (0:ℚ) ≤ t * (y.den : ℚ)))
    exact le_of_eq (by field_simp)

theorem good {P M B : ℕ} (p : Orders.Plan (number J.n).n (G ⧸ H))
    (pos : 0 < t)
    (a : Tolls.Charges (start R) (stop R) (labels R H d) (bill R U C) t P y)
    (b : p.Covers (graph R H) (length4 R y t U C) M B)
    (c : p.Routed (graph R H) (length4 R y t U C)) :
    (restore H y p).Good R H ((t:ℚ)/U/C) P M B := by
  rw [length_eq R H y t U C p] at b c
  refine ⟨fun _ ↦ abs_nonneg _,?_,?_,liftCover R H y p _ b,liftRoute R H y p _ c⟩
  · exact ((number J.n).e.symm.sum_comp (toll y)).le.trans (paid y P a.1 a.2.1)
  intro w closed nonzero
  have nz : (up R H w).gain ≠ 0 := by
    rw [upGain]
    exact fun eq ↦ nonzero ((QuotientAddGroup.eq_zero_iff _).mp eq)
  have le := a.2.2 (up R H w) (congrArg (number J.n).e.symm closed) nz
  have lb := (Int.cast_le (R := ℚ)).mpr le
  rw [Int.cast_mul] at lb
  have q := lb.trans (raw_bound R y t U C pos (up R H w).arcs)
  have hd := y.pos
  have h : 1 ≤ ((up R H w).arcs.map (raw R y t U C)).sum :=
    le_of_mul_le_mul_left (by rw [mul_one]; exact q)
      (by positivity : 0 < (t:ℚ) * y.den)
  have eq : raw R y t U C = fun k ↦ (restore H y p).len R ((t:ℚ)/U/C) ((number m).e k) :=
    funext fun k ↦ mul_left_cancel₀ (by norm_num : (4:ℚ) ≠ 0)
      (congrFun (length_eq R H y t U C p) k)
  rw [eq] at h
  simpa only [up,List.map_map,Function.comp_def,Equiv.apply_symm_apply] using h

end Atlas
end GroupOptimization.GeneralDeltaIP.Flow.Tables
