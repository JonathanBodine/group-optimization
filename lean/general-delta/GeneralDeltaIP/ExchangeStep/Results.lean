import GeneralDeltaChallenges.ExchangeStep
import GeneralDeltaIP.ExchangeLabels.Results

/-! # Incidence contributions at surviving and internal vertices -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Subdivision Replication Detour
open scoped Classical

namespace Incidence

variable {E V F K : Type} [Field K]
    (a z : E → V) (D : E → ℕ) (f : E) (w : F ⊕ Steps D → K)

private theorem apart (v : Survive V D f) (i : Fin (D f)) :
    nodes V D f v ≠ internal V D f i := by
  intro eq
  have bad : Sum.inl v = Sum.inr i := (labels (V := V) D f).1.1 eq
  cases bad

private theorem nodes_eq (v u : Survive V D f) :
    nodes V D f v = nodes V D f u ↔ v = u :=
  ⟨fun eq ↦ Sum.inl.inj ((labels (V := V) D f).1.1
    (a₁ := .inl v) (a₂ := .inl u) eq),congrArg _⟩

private theorem internal_eq (V : Type) (i j : Fin (D f)) :
    internal V D f i = internal V D f j ↔ i = j :=
  ⟨fun eq ↦ eq_of_heq (Sigma.mk.inj (Sum.inr.inj eq)).2,congrArg _⟩

private noncomputable def contribution {X : Type} (c : K) (dst src v : X) : K :=
  c * ((if dst = v then 1 else 0) - (if src = v then 1 else 0))

private noncomputable def term (v : Nodes V D) (j : Steps D) : K :=
  contribution (w (.inr j)) (target z D j) (source a D j) v

private theorem split [Fintype E] (v : Nodes V D) :
    original F K a z D w (.inr v) =
      (∑ j, term a z D w v (other D f j)) + ∑ j, term a z D w v (onPath D f j) := by
  let e := Equiv.ofBijective _ (labels (V := V) D f).2
  change ∑ j, term a z D w v j = _
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  rfl

private theorem path_zero (v : Survive V D f)
    (h : along F K D f w = 0 ∨ (v ≠ .inl (a f) ∧ v ≠ .inl (z f)))
    (j : Fin (D f + 1)) : term a z D w (nodes V D f v) (onPath D f j) = 0 := by
  unfold term contribution
  rcases h with zero|⟨ha,hz⟩
  · exact mul_eq_zero_of_left (congrFun zero j) _
  have src : source a D (onPath D f j) ≠ nodes V D f v := by
    cases j using Fin.cases with
    | zero => exact fun eq ↦ ha ((nodes_eq D f v (.inl (a f))).mp eq.symm)
    | succ i => exact (apart D f v i).symm
  have dst : target z D (onPath D f j) ≠ nodes V D f v := by
    cases j using Fin.lastCases with
    | last =>
      simp only [onPath,target,Fin.lastCases_last]
      exact fun eq ↦ hz ((nodes_eq D f v (.inl (z f))).mp eq.symm)
    | cast i =>
      simp only [onPath,target,Fin.lastCases_castSucc]
      exact (apart D f v i).symm
  simp [src,dst]

private theorem path_value (i : Fin (D f)) :
    (∑ j, term a z D w (internal V D f i) (onPath D f j)) =
      along F K D f w i.castSucc - along F K D f w i.succ := by
  simp only [term,contribution,mul_sub,sum_sub_distrib]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    have hit (j : Fin (D f)) : target z D (onPath D f j.castSucc) = internal V D f i ↔
        j = i := by
      simp only [onPath,target,Fin.lastCases_castSucc]
      exact internal_eq D f V j i
    have miss : target z D (onPath D f (Fin.last _)) ≠ internal V D f i := by
      simp [target,onPath,internal]
    simp [hit,miss,mul_ite,along,Replication.read]
  rw [Fin.sum_univ_succ]
  have hit (j : Fin (D f)) : source a D (onPath D f j.succ) = internal V D f i ↔
      j = i := internal_eq D f V j i
  have miss : source a D (onPath D f 0) ≠ internal V D f i := by
    simp [source,onPath,internal]
  simp [hit,miss,mul_ite,along,Replication.read]

end Incidence

open Incidence

theorem rhsAt : RhsAt := by
  intro E V F K _ _ _ _ a z D f w v h
  rw [Incidence.split a z D f,sum_eq_zero (fun j _ ↦ path_zero a z D f w v h j),add_zero]
  change - (∑ j : Kept D f, contribution (w (.inr (other D f j)))
    (last z D f j) (first a D f j) v) = _
  apply congrArg Neg.neg
  refine sum_congr rfl fun j _ ↦ ?_
  obtain ⟨src,dst⟩ := (ends a z D f).2.2 j
  simp only [term,contribution,src,dst,nodes_eq,first,last,rest,Function.comp_apply]
  congr 3

theorem internalAt : InternalAt := by
  intro E V F K _ _ _ _ a z D f w i
  rw [Incidence.split a z D f,path_value,add_eq_right]
  refine sum_eq_zero fun j _ ↦ ?_
  obtain ⟨src,dst⟩ := (ends a z D f).2.2 j
  simp [term,contribution,src,dst,apart]

end GroupOptimization.GeneralDeltaIP.PathExchange
