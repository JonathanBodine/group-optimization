import GeneralDeltaIP.FlowSeries.Steps

/-! # A minimal marked sublist still attains the original optimum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

theorem best_sublist (h : J.Ready r) (hy : J.optimal y)
    (o : D.Offered) (all : D.Reaches T y)
    (eq : cost J.T y - cost J.T J.x = ∑ i ∈ T, D.pay i)
    (sub : S ⊆ T) (fl : ∑ i ∈ S, D.delta i = 0)
    (label : ∑ i ∈ S, D.gain i = J.a - mark J.T J.x) (p : D.Reaches S z) :
    cost J.T z - cost J.T J.x = (∑ l ∈ S, D.pay l) ∧ J.optimal z := by
  have bz : J.feasible z := by
    have eb := p.balance.trans fl
    rw [effect_eq] at eb
    exact ⟨sub_eq_zero.mp eb,sub_left_inj.mp (p.marked.trans label)⟩
  obtain ⟨u,k⟩ := o (T \ S)
  have bu : J.effect u = 0 := by
    rw [k.balance,sum_sdiff_eq_sub sub,← all.balance,effect_eq,hy.1.1,fl,sub_zero,sub_self]
  rw [effect_eq] at bu
  have nonneg := h.quoted.best u (sub_eq_zero.mp bu)
  have b := k.2.2
  rw [sum_sdiff_eq_sub sub,← eq] at b
  have lo := hy.2 z bz
  have hi := p.2.2
  exact ⟨by omega,bz,fun w hw ↦ (show cost J.T z ≤ cost J.T y by omega).trans (hy.2 w hw)⟩

theorem thinSeries : ThinSeries := by
  intro G _ J r h y hy
  obtain ⟨I,D,T,o,conf,all,eq⟩ := steps h y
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
  obtain ⟨e,b⟩ := best_sublist h hy o all eq incl f a p
  refine ⟨I,D,S,z,o,⟨y,conf⟩,p,e,?_,b⟩
  intro U hu fl label
  have sm := least (S \ U) (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans incl),
    by rw [sum_sdiff_eq_sub hu,f,fl,sub_self],by rw [sum_sdiff_eq_sub hu,label,sub_zero,a]⟩)
  by_contra bad
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr bad
  exact sm.not_gt (card_lt_card ⟨sdiff_subset,fun le ↦ (mem_sdiff.mp (le (hu hi))).2 hi⟩)

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
