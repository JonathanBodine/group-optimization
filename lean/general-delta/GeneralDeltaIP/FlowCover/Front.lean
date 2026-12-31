import GeneralDeltaIP.FlowCover.Plan
import GeneralDeltaIP.FlowSound.Results

/-! # Which tables must be kept on a frontier -/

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

omit [AddCommGroup G] [Fintype G] in
theorem at_slot {j : Fin (J.T i).size} (h : J.contrib i j v ≠ 0) :
    ∃ k a, J.A i k = some (v,a) ∧ J.move i j k ≠ 0 := by
  by_contra! bad
  apply h
  rw [contrib,emit,Finset.sum_apply]
  refine sum_eq_zero fun l _ ↦ ?_
  cases eq : J.A i l with
  | none => simp [Terminals.pin]
  | some z =>
    obtain ⟨w,b⟩ := z
    by_cases he : v = w
    · subst w
      simp [bad l b eq]
    simp [Terminals.pin,Gain.Reading.unit,he]

theorem one_shore (nb : i ∉ s.R.busy s.W X) : ¬ J.straddles X i (s.y i) := by
  rintro ⟨⟨v,hv,nev⟩,⟨w,hw,new⟩⟩
  obtain ⟨l,b,pv,mv⟩ := at_slot nev
  obtain ⟨j,c,pw,mw⟩ := at_slot new
  have iff := uncovered s.ready s.trace s.both nb pv pw mv mw
  exact hw (mem_filter.mpr ⟨mem_univ _,mt iff.mpr (mem_filter.mp hv).2⟩)

theorem paid_at (nb : i ∉ s.R.busy s.W X) (eq : J.A i k = some (v,a))
    (ne : J.move i (s.y i) k ≠ 0) :
    J.paid X i ↔ ¬ pending X v := by
  rw [Sound.paid_iff (z := s.y) s.ready.valid (s.one_shore nb)
    (Sound.moved s.ready.valid eq (sub_ne_zero.mp ne))]
  simp [past]

theorem frontier {Z : J.Level} (sub : s.R.busy s.W Z ⊆ s.busy X Y) :
    J.front Z (s.guess X Y) = J.front Z s.u := by
  funext i
  by_cases hi : i ∈ s.busy X Y
  · simp [front,guess,setAside,hi]
  have no : ¬ J.straddles Z i (s.u i) := by
    by_cases h : s.u i = J.x i
    · simp [h,straddles]
    rw [(s.changed h).2.1]
    exact s.one_shore fun q ↦ hi (sub q)
  unfold front
  rw [ite_eq_right no]
  simp [guess,setAside,hi]

end Plan

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
