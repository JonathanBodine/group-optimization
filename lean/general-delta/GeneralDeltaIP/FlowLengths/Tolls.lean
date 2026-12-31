import GeneralDeltaIP.FlowLengths.Totals

/-! # Charging both signs at the two ends of every occurrence -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths

open Finset GainGraphs Flow.Tables.Instance
open scoped Classical

variable {G E : Type} [AddCommGroup G] {r : ℕ} {J : Instance G}
  {R : J.Roots E} {y : J.Word} {Ls : List (SimpleCycle R.graph)}
  {A : Atlas J.n G} {H : AddSubgroup G} {b : ℚ} {P M B : ℕ}

def pair (A : Atlas J.n G) (v : State (Fin J.n)) := A.y v + A.y (mate v)

def paid (A : Atlas J.n G) (R : J.Roots E) (e : E × Bool) :=
  pair (J := J) A (R.graph.tail e) + pair (J := J) A (R.graph.head e)

theorem pair_nn (good : A.Good R H b P M B) (v) : 0 ≤ pair (J := J) A v :=
  add_nonneg (good.nonneg _) (good.nonneg _)

theorem paid_nn (good : A.Good R H b P M B) (e) : 0 ≤ paid A R e :=
  add_nonneg (pair_nn good _) (pair_nn good _)

theorem paid_eq (A : Atlas J.n G) (R : J.Roots E) (e : E × Bool) :
    paid A R e = pair (J := J) A (R.dart e.1).tail + pair (J := J) A (R.dart e.1).head := by
  have he (v : State (Fin J.n)) : pair (J := J) A (mate v) = pair (J := J) A v := by
    simp [pair,mate,add_comm]
  rcases e with ⟨u,_|_⟩ <;> simp [paid,Roots.graph,gainLift,he,add_comm]

theorem paid_one (good : A.Good R H b P M B) (C : SimpleCycle R.graph) :
    tally C.arcs (paid A R) ≤ 4 * (P : ℚ) := by
  let v := pair (J := J) A
  have eq : (∑ x, v x) = 2 * ∑ x, A.y x := by
    let f : Equiv.Perm (State (Fin J.n)) := ⟨mate,mate,by simp [Function.LeftInverse,mate],
      by simp [Function.RightInverse,Function.LeftInverse,mate]⟩
    exact (sum_add_distrib).trans
      (by rw [two_mul]; exact congrArg (_ + ·) (Equiv.sum_comp f A.y))
  have t := tail_one v (pair_nn good) C
  have h := ends v C.follows
  rw [C.closed] at h
  unfold paid
  rw [tally_add]
  change tally C.arcs (fun j ↦ v (R.graph.tail j)) +
    tally C.arcs (fun j ↦ v (R.graph.head j)) ≤ _
  linarith [good.budget]

variable [Fintype G]

theorem paid_all (good : A.Good R H b P M B) (tr : Trace R y Ls) :
    tally (arcs Ls) (paid A R) ≤ 4 * Fintype.card G * (P : ℚ) := by
  rw [mul_assoc,mul_left_comm]
  exact many _ _ (by positivity) (paid_one good) _ tr.few.le

theorem used (tr : Trace R y Ls) {i k} (ne : J.move i (y i) k ≠ 0) :
    ∃ e ∈ arcs Ls, R.table e.1 = i ∧ (k = R.plus e.1 ∨ k = R.minus e.1) := by
  by_contra! no
  have eq : ((arcs Ls).map (R.usage i k)).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    by_cases j : R.table e.1 = i
    · obtain ⟨p,q⟩ := no e he j
      simp [Roots.usage,rootKey,p,q]
    simp [Roots.usage,j]
  exact ne (abs_eq_zero.mp ((tr.counts i k).trans eq))

theorem toll_small (good : A.Good R H b P M B) (tr : Trace R y Ls) {i}
    (small : part R (arcs Ls) (paid A R) i < 1/16)
    (k v a) (atv : J.A i k = some (v,a)) (ne : J.move i (y i) k ≠ 0) (s) :
    A.y (v,s) < 1/16 := by
  obtain ⟨e,mem,rfl,hk⟩ := used tr ne
  have bound : paid A R e < 1/16 := by
    refine lt_of_le_of_lt ?_ small
    have h := within (arcs Ls)
      (fun j ↦ if R.table j.1 = R.table e.1 then paid A R j else 0)
      (fun _ ↦ by split; exact paid_nn good _; exact le_rfl) mem
    simpa only [ite_true,part] using h
  have step : A.y (v,s) ≤ pair (J := J) A (v,a) := by
    have u := good.nonneg (v,true)
    have w := good.nonneg (v,false)
    cases s <;> cases a <;> simp [pair,mate] <;> linarith
  refine lt_of_le_of_lt (step.trans ?_) bound
  rw [paid_eq]
  rcases hk with rfl|rfl
  · rw [Option.some.inj (atv.symm.trans (R.atPlus _))]
    exact le_add_of_nonneg_right (pair_nn good _)
  rw [Option.some.inj (atv.symm.trans (R.atMinus _))]
  exact le_add_of_nonneg_left (pair_nn good _)

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Lengths
