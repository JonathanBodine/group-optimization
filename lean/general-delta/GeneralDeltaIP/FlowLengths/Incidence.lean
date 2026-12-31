import GeneralDeltaIP.FlowLengths.Totals

/-! # At most six signed tails from any table on a simple cycle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

def site (J : Instance G) (i : Fin J.s) (k : Fin 3) : Finset (State (Fin J.n)) :=
  match J.A i k with
  | none => ∅
  | some v => {v,mate v}

def ports (J : Instance G) (i : Fin J.s) := univ.biUnion (site J i)

omit [AddCommGroup G] in
theorem ports_card (J : Instance G) (i : Fin J.s) : (ports J i).card ≤ 6 := by
  refine (card_biUnion_le_card_mul _ (site J i) 2 ?_).trans (by simp)
  intro k _
  unfold site
  split
  · simp
  exact (card_insert_le ..).trans (by simp)

theorem tail_port (R : J.Roots E) (e : E × Bool) :
    R.graph.tail e ∈ ports J (R.table e.1) := by
  rcases e with ⟨e,_|_⟩
  · exact mem_biUnion.mpr ⟨R.minus e,mem_univ _,by
      simp [site,R.atMinus,Roots.graph,gainLift]⟩
  exact mem_biUnion.mpr ⟨R.plus e,mem_univ _,by
    simp [site,R.atPlus,Roots.graph,gainLift]⟩

variable [Fintype G]

theorem count (tr : Trace R y Ls) (i : Fin J.s) :
    part R (arcs Ls) (fun _ ↦ 1) i ≤ 6 * (Fintype.card G : ℚ) := by
  let f := fun e : E × Bool ↦ if R.table e.1 = i then (1:ℚ) else 0
  let v := fun x ↦ if x ∈ ports J i then (1:ℚ) else 0
  rw [mul_comm]
  refine many f 6 (by norm_num) (fun C ↦ ?_) Ls tr.few.le
  refine le_trans (tally_le _ f (fun j ↦ v (R.graph.tail j)) ?_) ?_
  · intro e
    by_cases eq : R.table e.1 = i
    · subst i
      simp [v,f,tail_port]
    simp [f,v,eq]
    split <;> norm_num
  refine le_trans (tail_one v (by intro; unfold v; split <;> norm_num) C) ?_
  simpa [v] using (show ((ports J i).card : ℚ) ≤ 6 by exact_mod_cast ports_card J i)

theorem coordinate (tr : Trace R y Ls) (i : Fin J.s) (k : Fin 3) :
    |J.move i (y i) k| ≤ ((6 * Fintype.card G : ℕ) : ℤ) := by
  rw [tr.counts]
  suffices tally (arcs Ls) (fun e ↦ (R.usage i k e : ℚ)) ≤ 6 * Fintype.card G by
    rw [tally_cast] at this
    exact_mod_cast this
  refine le_trans (tally_le _ _ _ ?_) (count tr i)
  intro e
  simp only [Roots.usage,rootKey]
  split_ifs <;> norm_num

theorem lossBound (ok : J.Ready r) (tr : Trace R y Ls) :
    tally (arcs Ls) (fun e ↦ (J.q.loss (R.table e.1) : ℚ)) ≤
      6 * Fintype.card G * (J.q.R : ℚ) := by
  rw [← part_sum R,← ok.quoted.budget,Int.cast_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have he : part R (arcs Ls) (fun e ↦ (J.q.loss (R.table e.1) : ℚ)) i =
      J.q.loss i * part R (arcs Ls) (fun _ ↦ 1) i := by
    unfold part
    rw [← tally_mul]
    congr 1
    funext e
    split <;> simp_all
  rw [he,mul_comm]
  exact mul_le_mul_of_nonneg_right (count tr i) (by exact_mod_cast ok.quoted.nonneg i)

theorem arcWeight (ok : J.Ready r) (tr : Trace R y Ls) {t : ℤ}
    (lb : 2*J.q.R ≤ J.excess y) (ub : J.excess y ≤ t) :
    tally (arcs Ls) (fun e ↦ (R.w e.1 : ℚ)) ≤ (1 + 6 * Fintype.card G) * (t : ℚ) := by
  have cost : tally (arcs Ls) (fun e ↦ (R.fee e : ℚ)) ≤ (t : ℚ) := by
    rw [tally_cast]
    exact_mod_cast tr.bill.trans ub
  have b : 2 * (J.q.R:ℚ) ≤ t := by exact_mod_cast lb.trans ub
  have eq (e : E × Bool) : (R.w e.1 : ℚ) = (R.fee e : ℚ) + 2 * J.q.loss (R.table e.1) := by
    simp [Roots.fee]
  simp_rw [eq]
  rw [tally_add,tally_mul]
  linarith [lossBound ok tr,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (Fintype.card G:ℚ))]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths
