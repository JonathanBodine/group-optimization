import GeneralDeltaChallenges.FlowBusy

/-! # Crossed arcs and the support of a traced move -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Instance G}
  {E : Type} {R : J.Roots E}

theorem Roots.busy_card (R : J.Roots E) (W : List (Walk R.graph))
    (X : Finset (State (Fin J.n))) : (R.busy W X).card ≤ Atlas.hits R.graph W X := by
  unfold busy Atlas.hits
  exact (List.toFinset_card_le _).trans (List.length_map ..).le

variable {W : List (Walk R.graph)} {X : Finset (State (Fin J.n))}
  {i : Fin J.s} {k : Fin 3} {u : E}

theorem Roots.no_cross (nb : i ∉ R.busy W X) (table : R.table u = i)
    (all : ∀ s : Bool, (u,s) ∈ W.flatMap Walk.arcs) :
    ∀ s, ¬ Atlas.crosses R.graph X (u,s) := by
  intro s h
  apply nb
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(u,s),List.mem_filter.mpr ⟨all s,decide_eq_true h⟩,table⟩)

omit [AddCommGroup G] in
theorem Roots.ends_ne (R : J.Roots E) (u : E) : R.plus u ≠ R.minus u := by
  intro h
  have eq := R.atPlus u
  rw [h,R.atMinus] at eq
  exact (R.dart u).diff (congrArg Prod.fst (Option.some.inj eq.symm))

omit [AddCommGroup G] in
private theorem usage_zero (R : J.Roots E) (i) (k) (L : List (E × Bool)) :
    ((L.map (R.usage i k)).sum = 0) ↔ ∀ e ∈ L, R.usage i k e = 0 := by
  have nn (e) : 0 ≤ R.usage i k e := by unfold Roots.usage; split <;> simp
  induction L with
  | nil => simp
  | cons e L ih =>
    have := nn e
    have : 0 ≤ (L.map (R.usage i k)).sum :=
      List.sum_nonneg fun _ hj ↦ by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj; exact nn j
    rw [List.map_cons,List.sum_cons,List.forall_mem_cons]
    constructor
    · intro h
      exact ⟨by omega,ih.mp (by omega)⟩
    rintro ⟨h,hs⟩
    rw [h,ih.mpr hs,zero_add]

variable [Fintype G] {y : J.Word} {L : List (SimpleCycle R.graph)}

theorem Trace.moved (trace : Trace R y L) :
    J.move i (y i) k ≠ 0 ↔ ∃ e ∈ L.flatMap (fun C ↦ C.arcs),
      R.table e.1 = i ∧ (k = R.plus e.1 ∨ k = R.minus e.1) := by
  rw [← abs_ne_zero,trace.counts,Ne,usage_zero]
  push Not
  apply exists_congr
  intro e
  have := R.ends_ne e.1
  by_cases eq : R.table e.1 = i
  · by_cases a : k = R.plus e.1
    · simp [Roots.usage,eq,a,rootKey,this]
    by_cases b : k = R.minus e.1
    · simp [Roots.usage,eq,b,rootKey,this.symm]
    simp [Roots.usage,eq,a,b,rootKey]
  simp [Roots.usage,eq]

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
