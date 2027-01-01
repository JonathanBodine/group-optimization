import GeneralDeltaChallenges.AstraPlanarMoves
import GeneralDeltaIP.Paper6.TableMoves

/-! # Exchange steps without a site-separation assumption -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

/- The proof from Paper6.TableMoves needs only the exchange field of
Placed. Repeat the two constructions with that field alone and use its
optimal_subset lemma directly. -/
theorem allMoves (h : ∀ i, (J.T i).Exchange) (y : J.Word) :
    ∃ (I : Type) (D : J.Series I) (U : Finset I),
      D.Offered ∧ D.Conformal y ∧ D.Reaches U y ∧
      cost J.T y - cost J.T J.x = ∑ l ∈ U, D.pay l := by
  choose d v a p info using fun i ↦ h i (J.x i) (y i)
  let D : J.Series (Σ i, Fin (d i)) :=
    ⟨Sigma.fst,fun l ↦ v l.1 l.2,fun l ↦ a l.1 l.2,fun l ↦ p l.1 l.2⟩
  have all_cost : cost J.T y - cost J.T J.x = ∑ l, D.pay l := by
    rw [Fintype.sum_sigma,cost,cost,← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ (info i).2.2.1.symm
  refine ⟨_,D,univ,?_,fun l ↦ (info l.1).2.2.2.1 l.2,⟨?_,?_,all_cost.le⟩,all_cost⟩
  · intro S
    let U (i) := univ.filter (fun j ↦ (⟨i,j⟩ : Σ k, Fin (d k)) ∈ S)
    choose w res using fun i ↦ (info i).2.2.2.2 (U i)
    choose z key using fun i ↦ (res i).1
    refine ⟨z,fun i ↦ ?_,?_,?_⟩
    · change J.move i (z i) = portion Sigma.fst D.step S i
      rw [portion_sigma,move,(key i).1,add_sub_cancel_left]
    · intro i
      change (J.T i).h (z i) - (J.T i).h (J.x i) = portion Sigma.fst D.gain S i
      rw [portion_sigma,(key i).2.1,add_sub_cancel_left]
    rw [← total_portions D.slot D.pay S,cost,cost,← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    change _ ≤ portion Sigma.fst D.pay S i
    rw [portion_sigma,(key i).2.2]
    exact sub_le_iff_le_add'.mpr (res i).2
  · intro i
    change J.move i (y i) = portion Sigma.fst D.step univ i
    rw [portion_sigma]
    simp only [mem_univ,filter_true]
    exact (info i).1.symm
  intro i
  change J.shift i (y i) = portion Sigma.fst D.gain univ i
  rw [portion_sigma]
  simp only [mem_univ,filter_true]
  exact (info i).2.1.symm

theorem thinMoves (h : ∀ i, (J.T i).Exchange)
    (opt : ∀ y, total J.A J.T y = total J.A J.T J.x → cost J.T J.x ≤ cost J.T y)
    (target : ∃ y, J.feasible y) :
    ∃ (I : Type) (D : J.Series I) (S : Finset I) (z : J.Word), D.Tight S z := by
  obtain ⟨y₀,hy₀⟩ := target
  obtain ⟨y,memY,lowY⟩ := (univ.filter J.feasible).exists_min_image (cost J.T)
    ⟨y₀,mem_filter.mpr ⟨mem_univ _,hy₀⟩⟩
  have hy : J.optimal y := ⟨(mem_filter.mp memY).2,
    fun w hw ↦ lowY w (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩
  obtain ⟨I,D,T,o,conf,all,eq⟩ := allMoves h y
  let good (S : Finset I) := (∑ i ∈ S, D.delta i) = 0 ∧
    (∑ i ∈ S, D.gain i) = J.a - mark J.T J.x
  have mem : T ∈ T.powerset.filter good := by
    have fl := all.balance
    rw [effect_eq,hy.1.1,sub_self] at fl
    exact mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fl.symm,
      all.marked.symm.trans (congrArg (· - mark J.T J.x) hy.1.2)⟩
  obtain ⟨S,ok,least⟩ := (T.powerset.filter good).exists_min_image Finset.card ⟨T,mem⟩
  obtain ⟨sub,f,a⟩ := mem_filter.mp ok
  have incl := mem_powerset.mp sub
  obtain ⟨z,p⟩ := o S
  obtain ⟨e,b⟩ := optimal_subset opt hy o all eq incl f a p
  refine ⟨I,D,S,z,o,⟨y,conf⟩,p,e,?_,b⟩
  intro U hu fl label
  have sm := least (S \ U) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans incl),
    by rw [sum_sdiff_eq_sub hu,f,fl,sub_self],by rw [sum_sdiff_eq_sub hu,label,sub_zero,a]⟩)
  by_contra bad
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr bad
  exact sm.not_gt (card_lt_card ⟨sdiff_subset,fun le ↦ (mem_sdiff.mp (le (hu hi))).2 hi⟩)

end GroupOptimization.GeneralDeltaIP.Astra.Planar
