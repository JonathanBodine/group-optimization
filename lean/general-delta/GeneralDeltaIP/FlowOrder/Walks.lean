import GeneralDeltaIP.FlowOrder.Assembly
import GeneralDeltaIP.FlowOrder.Distance

/-! # Concatenating arbitrary directed walks with unit-length jumps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical
open NetworkOpt

variable {n : ℕ} {d : Space n}

namespace Trace

def prepend (T : Trace d) (x : Fin n) (a : ℚ) (h : d.dist x (T.x 0) ≤ a) : Trace d where
  x := fun i ↦ Nat.casesOn i x T.x
  t := fun i ↦ Nat.casesOn i 0 (fun j ↦ a + T.t j)
  last := T.last + 1
  start := rfl
  cost := by
    rintro (_|i) (_|j) le
    · rw [d.self,sub_self]
    · change d.dist x (T.x j) ≤ a + T.t j - 0
      linarith [d.tri x (T.x 0) (T.x j),T.cost 0 j (Nat.zero_le _),T.start]
    · omega
    change d.dist (T.x i) (T.x j) ≤ (a + T.t j) - (a + T.t i)
    linarith [T.cost i j (by omega)]

theorem prepend_changes (T : Trace d) (x : Fin n) (a : ℚ) (h : d.dist x (T.x 0) ≤ a)
    (A : Finset (Fin n)) :
    (T.prepend x a h).changes A = T.changes A + (if x ∈ A ↔ T.x 0 ∈ A then 0 else 1) := by
  unfold changes
  change ∑ i ∈ range (T.last+1), _ = _
  rw [sum_range_succ']
  rfl

end Trace

variable {n e : ℕ} {G : Type} [AddCommGroup G] (D : Digraph G n e)
    (w : Fin e → ℚ) (h : 0 ≤ w)

theorem attach (x : Fin n) (l : List (Fin e)) (T : Trace (metric D w h))
    (path : Follows D x l (T.x 0)) :
    ∃ U : Trace (metric D w h), U.x 0 = x ∧ U.t U.last = (l.map w).sum + T.t T.last ∧
      ∀ A, U.changes A =
        (l.filter fun j ↦ decide (crosses D A j)).length + T.changes A := by
  induction l generalizing x with
  | nil => exact ⟨T,path.symm,by simp,by simp⟩
  | cons j l ih =>
    obtain ⟨hx,hp⟩ := path
    obtain ⟨U,eq,time,c⟩ := ih _ hp
    have cost : (metric D w h).dist x (U.x 0) ≤ w j := by
      rw [eq]
      change distance D w x (D.head j) ≤ w j
      simpa only [List.map_singleton,List.sum_singleton] using
        distance_le D w h x (D.head j) (l := [j]) ⟨hx,rfl⟩
    refine ⟨U.prepend x _ cost,rfl,?_,?_⟩
    · change w j + U.t U.last = _
      simp [time,add_assoc]
    intro A
    rw [Trace.prepend_changes,eq,c]
    simp only [← hx,List.filter_cons,crosses]
    split_ifs <;> simp_all
    omega

theorem concatenate (v : Fin n) (W : List (Walk D)) :
    ∃ U : Trace (metric D w h),
      U.t U.last = ((W.flatMap Walk.arcs).map w).sum + W.length ∧
      ∀ A, hits D W A ≤ U.changes A := by
  induction W with
  | nil =>
    let T : Trace (metric D w h) := ⟨fun _ ↦ v,fun _ ↦ 0,0,rfl,
      fun i j _ ↦ by simp [(metric D w h).self]⟩
    exact ⟨T,by simp [T],by simp [hits]⟩
  | cons p W ih =>
    obtain ⟨T,time,ok⟩ := ih
    have link : (metric D w h).dist p.finish (T.x 0) ≤ 1 := distance_cap D w h p.finish (T.x 0)
    let U := T.prepend p.finish 1 link
    obtain ⟨R,_,hc,changes⟩ := attach D w h p.start p.arcs U p.follows
    refine ⟨R,?_,?_⟩
    · have eq : U.t U.last = 1 + T.t T.last := rfl
      rw [hc,eq,time]
      simp
      ring
    intro A
    rw [changes]
    unfold U
    rw [Trace.prepend_changes]
    simp only [hits,List.flatMap_cons,List.filter_append,List.length_append]
    exact Nat.add_le_add_left ((ok A).trans (Nat.le_add_right ..)) _

end GroupOptimization.GeneralDeltaIP.Flow.Orders
