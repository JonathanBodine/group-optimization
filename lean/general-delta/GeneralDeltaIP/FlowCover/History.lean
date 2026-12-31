import GeneralDeltaIP.FlowCover.Local

/-! # Balance and gain on two consecutive records of the optimum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

theorem hist_disjoint (X Y : J.Level) :
    J.separate (s.hist X) (J.token X Y s.u) := by
  intro i h
  by_cases hx : J.paid X i
  · simp [token,payNow,hx]
  exact (h (by simp [hist,hx])).elim

theorem hist_add (le : Y ⊆ X) :
    J.overlay (s.hist X) (J.token X Y s.u) = s.hist Y := by
  funext i
  by_cases hx : J.paid X i
  · have hy := Sound.paid_of le hx
    by_cases h : s.u i = J.x i <;> simp [overlay,hist,token,payNow,hx,hy,h]
  simp [overlay,hist,token,payNow,hx]

theorem guess_disjoint (X Y : J.Level) :
    J.separate (J.token X Y (s.guess X Y)) (s.localPart X Y) := by
  apply separate.symm
  intro i h
  have idle := (s.inside h).2.1
  simp [token,guess,setAside,idle]

theorem guess_add (X Y : J.Level) :
    J.overlay (J.token X Y (s.guess X Y)) (s.localPart X Y) = J.token X Y s.u := by
  funext i
  by_cases h : J.payNow X Y i
  · by_cases hi : i ∈ s.busy X Y
    · by_cases hn : s.u i = J.x i <;> simp [overlay,token,guess,localPart,setAside,h,hi,hn]
    simp [overlay,token,guess,localPart,setAside,h,hi]
  simp [overlay,token,localPart,h]

theorem rest (s : Plan J E m) : J.effect s.d + J.effect s.u = 0 := by
  rw [← s.disjoint.effect,s.combine,effect_eq,s.trace.best.1.1,sub_self]

theorem fits (le : Y ⊆ X) : (s.trial X Y).Fits s.d (s.localPart X Y) := by
  constructor
  · funext v
    change J.effect (s.localPart X Y) v =
      if newAt (J := J) X Y v then -(J.effect s.d v + J.effect (s.guess X Y) v) else 0
    have h := congrFun (s.guess_disjoint X Y).effect v
    rw [s.guess_add,Pi.add_apply,Sound.token_effect s.ready.valid le,
      Sound.token_effect s.ready.valid le,
      s.frontier (Z := X) (subset_union_left),
      s.frontier (Z := Y) (subset_union_right)] at h
    have d := congrFun s.rest v
    rw [Pi.add_apply,Pi.zero_apply] at d
    split <;> rename_i cond <;> simp only [cond,ite_true,ite_false] at h <;> omega
  change J.net (s.localPart X Y) = J.net (s.hist Y) - J.net (s.hist X) -
    J.net (J.token X Y (s.guess X Y))
  rw [← s.hist_add le,(s.hist_disjoint X Y).net,← s.guess_add X Y,(s.guess_disjoint X Y).net]
  abel

theorem price (le : Y ⊆ X) :
    cost J.T (s.hist Y) = cost J.T (s.hist X) + cost J.T (J.token X Y (s.guess X Y)) +
      cost J.T (s.localPart X Y) - 2 * cost J.T J.x := by
  rw [← s.hist_add le,(s.hist_disjoint X Y).cost_eq,← s.guess_add X Y,
    (s.guess_disjoint X Y).cost_eq]
  omega

end Plan

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
