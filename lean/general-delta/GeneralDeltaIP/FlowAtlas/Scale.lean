import GeneralDeltaIP.FlowAtlas.Restore

/-! # Integer scaling and the vertex deletion alternative -/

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

def labels : Labelling.{0} (number m).n :=
  ⟨h,G ⧸ H,inferInstance,d,(graph R H).gain,0⟩

def bill (k : Id m) : ℤ := U * (C : ℤ) * R.w ((number m).e k).1

def mirror (k : Id n) := (number n).e.symm (mate ((number n).e k))

def length4 (k : Id m) : ℚ :=
  4 * ((bill R U C k : ℚ) / t + toll y (stop R k) + toll y (mirror (start R k)))

theorem length_eq (p : Orders.Plan (number J.n).n (G ⧸ H)) :
    length4 R y t U C = fun k ↦ 4 * (restore H y p).len R ((t : ℚ) / U / C) ((number m).e k) := by
  funext k
  simp only [length4,len,restore,bill,stop,start,mirror,Equiv.apply_symm_apply,
    Int.cast_mul,Int.cast_natCast,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem bill_nn (ok : J.Ready r) (k) : 0 ≤ bill R U C k :=
  mul_nonneg (by positivity) (Instance.weight_nonneg ok _ _)

theorem length_nn (ok : J.Ready r) (pos : 0 < t) : 0 ≤ length4 R y t U C := by
  intro k
  have := bill_nn R U C ok k
  change 0 ≤ 4 * _
  unfold toll
  positivity

theorem survive {K F c : ℕ} (pos : 0 < U) (hf : 0 < F)
    (h : Tolls.Robust (start R) (stop R) (labels R H d) (bill R U (K*F)) t F c) :
    Robust R H K c ((t : ℚ) / U) := by
  obtain ⟨S,cost,cycles⟩ := h
  refine ⟨S.map (number m).e.toEmbedding,?_,?_⟩
  · rw [Finset.sum_map,le_div_iff₀ (by positivity)]
    have bound : ∑ k ∈ S, (bill R U (K*F) k : ℚ) ≤ (F : ℚ) * t := by exact_mod_cast cost
    simp only [bill,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Finset.mul_sum] at bound
    apply le_of_mul_le_mul_left _ (show 0 < (F:ℚ) by positivity)
    convert bound using 1
    simp only [Equiv.toEmbedding_apply]
    ring
  intro X hx
  obtain ⟨z,nz,dis,mem⟩ := cycles (X.map (number J.n).e.symm.toEmbedding) (by simpa)
  refine ⟨cycle R H z,outside R H z nz,apart R H z X dis,?_⟩
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (show j ∈ z.arcs.map (number m).e from hj)
  exact mem_map.mpr ⟨k,mem k hk,rfl⟩

end Atlas
end GroupOptimization.GeneralDeltaIP.Flow.Tables
