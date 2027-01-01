import GeneralDeltaIP.AstraWalks.Routing
import GeneralDeltaIP.AstraWalks.MassPrices

/-! # Strictly cheap paths over arbitrary real weights and masses -/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset GainGraphs
open scoped Classical

theorem pathRounding : PathRounding := by
  intro n e G I _ D A B c P w k ω non _ hk start stop hw vol load cheap
  obtain ⟨y,hy,sum,cap⟩ := rationalMass (fun i v ↦ v ∈ (P i).toWalk.verts) w k
    (fun i ↦ (hw i).le) vol load
  obtain ⟨d,hd,upper⟩ := rationalPrices (fun i ↦ (P i).arcs) c ω cheap
  obtain ⟨L,ha,hb,le⟩ := pathsQ d P y (fun j ↦ by exact_mod_cast (show 0 ≤ c j from non j).trans (hd j))
    start stop hy sum cap
  refine ⟨L,ha,hb,?_⟩
  have path (l : List (Fin e)) : (l.map c).sum ≤ ((l.map d).sum : ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add]
      exact add_le_add (hd a) ih
  have sy : ∑ i, (y i : ℝ) = k := by exact_mod_cast sum
  have pos : ∃ i, 0 < (y i : ℝ) := by
    by_contra! h
    have := sum_nonpos (s := univ) fun i _ ↦ h i
    rw [sy] at this
    exact (show (0 : ℝ) < k by positivity).not_ge this
  calc
    _ ≤ ∑ i, (((L.path i).arcs.map d).sum : ℝ) := sum_le_sum fun i _ ↦ path _
    _ ≤ ∑ i, (y i : ℝ) * (((P i).arcs.map d).sum : ℝ) := by exact_mod_cast le
    _ < ∑ i, (y i : ℝ) * ω := by
      obtain ⟨i,hi⟩ := pos
      exact sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (upper j).le (by exact_mod_cast hy j))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left (upper i) hi⟩
    _ = _ := by rw [← sum_mul,sy]

end GroupOptimization.GeneralDeltaIP.AstraWalks
