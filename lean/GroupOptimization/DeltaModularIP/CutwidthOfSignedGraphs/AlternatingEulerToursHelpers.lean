import GroupOptimization.DeltaModularIP.CutwidthOfSignedGraphs.Definitions
import GroupOptimization.DeltaModularIP.Shared.Flow.Equality

noncomputable section

namespace GroupOptimization.DeltaModularIP

variable {V E : Type}

open Cutwidth

variable [Fintype V] [Fintype E]

open Finset

variable [DecidableEq V]

variable {H' : SignedGraph V E} {a q b : ℕ}

open Shared.Flow GainGraphs
open private Shared.Flow.Equality.telescope from GroupOptimization.DeltaModularIP.Shared.Flow.Equality

variable {C : (underlying H').ConnectedComponent}

theorem alternatingEulerTours_aux_rotate {n} (i : Fin n) :
    finRotate n i = SignedGraph.next i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply Fin.ext
    rw [coe_finRotate]
    change _ = (i.val + 1) % (n+1)
    split
    · subst i; simp
    · rw [Nat.mod_eq_of_lt (by have h := Fin.lt_last_iff_ne_last.mpr (by assumption : i ≠ Fin.last n); exact Nat.succ_lt_succ h)]

omit [Fintype V] [Fintype E] in
theorem alternatingEulerTours_aux_diff (τ : EulerTour H' C) (x : V) (i : Fin τ.n) :
    let j := SignedGraph.next i
    H'.incidence x (τ.e j) = (if x = τ.v i then (τ.d i : ℤ) else 0) -
      (if x = τ.v j then (τ.d j : ℤ) else 0) := by
  have h := τ.step i
  simp only [SignedGraph.CoverArc,SignedGraph.mate,Prod.mk.injEq] at h
  rcases h with ⟨⟨p,r⟩,s,t⟩|⟨⟨p,r⟩,s,t⟩ <;>
    simp [SignedGraph.incidence,p,r,s,t,sub_eq_add_neg] <;> split_ifs <;> ring

omit [Fintype V] [Fintype E] in
theorem alternatingEulerTours_aux_sum (τ : EulerTour H' C) (x : V)
    (i j : Fin τ.n) (hij : i ≤ j) :
    ∑ e ∈ (Ioc i j).map τ.e, H'.incidence x e =
      (if x = τ.v i then (τ.d i : ℤ) else 0) - (if x = τ.v j then (τ.d j : ℤ) else 0) := by
  by_cases he : i = j
  · subst j; simp
  let k : Fin τ.n := ⟨j.val-1,by omega⟩
  have hk : k.val + 1 = j.val := by dsimp [k]; omega
  have hs := alternatingEulerTours_aux_diff τ x k
  dsimp only at hs
  rw [alternatingTrailSignProduct_aux_next hk] at hs
  have hset : Ioc i j = insert j (Ioc i k) := by
    ext
    simp only [mem_insert,mem_Ioc]
    omega
  have ih := alternatingEulerTours_aux_sum τ x i k (by omega)
  rw [sum_map] at ih
  rw [sum_map,hset,sum_insert (by simp; omega),hs,ih]
  abel
termination_by j.val
decreasing_by omega

end GroupOptimization.DeltaModularIP
end
