import GeneralDeltaIP.FlowTables.Spec
import GeneralDeltaIP.PanelBest.Results
import GeneralDeltaIP.PairPricing.Check

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open Gain

namespace Model

variable {J : Base} {t q : ℕ} {U : Model J t} {I : Gain.Box J.n}
  {c : Fin J.n → ℤ} {out : Value}

def report (U : Model J t) (yes : Prop) (x : Tables.Pick U.T) : Value :=
  if yes ∧ J.T *ᵥ U.word x = J.f then withResult (.integerVector (U.word x)) else noResult

theorem candidate (yes : Prop) (x : Tables.Pick U.T) :
    Panel.Candidate (n := J.n) (U.report yes x) := by
  unfold report
  split
  · exact .inr ⟨_,rfl⟩
  exact .inl rfl

theorem combine (h : U.Sound I c q) {yes : Fin (bids J.n) → Prop}
    {x : Fin (bids J.n) → Tables.Pick U.T}
    (a : ∀ j, Tables.answer U.A U.T (U.request j) J.L.r (yes j) (x j))
    (best : Panel.Best c (fun j ↦ U.report (yes j) (x j)) out) : J.optimal I c out := by
  have win (y) (hy : J.feasible I y) :
      ∃ j z, U.report (yes j) (x j) = withResult (.integerVector z) ∧ c ⬝ᵥ z ≤ c ⬝ᵥ y := by
    obtain ⟨j,w,eq,mark,cost⟩ := h.cover y hy
    obtain ⟨pos,cheap⟩ := (a j).2 w eq mark
    obtain ⟨u,v⟩ := (a j).1 pos
    obtain ⟨valid,price⟩ := h.realize ⟨y,hy.2.1⟩ j _ u v
    exact ⟨j,U.word (x j),ite_eq_left ⟨pos,valid.2.1⟩,price.le.trans (cheap.trans cost)⟩
  rcases best with ⟨he,empty⟩|⟨z,j,he,chosen,low⟩
  · refine .inl ⟨he,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨i,w,hw,_⟩ := win y hy
    cases (empty i).symm.trans hw
  have eq : U.report (yes j) (x j) = withResult (.integerVector z) := chosen.trans he
  unfold report at eq
  split at eq
  · rename_i ok
    have e := eq_of_heq (Value.vec.inj (Value.pair.inj eq).2).2
    have ez : U.word (x j) = z := funext fun l ↦ Int.cast_injective (α := ℚ)
      (Value.rat.inj (congrFun e l))
    obtain ⟨u,v⟩ := (a j).1 ok.1
    refine .inr ⟨z,he,ez ▸ (h.realize ⟨_,ok.2⟩ j _ u v).1,fun y hy ↦ ?_⟩
    obtain ⟨i,w,hw,le⟩ := win y hy
    exact (low i w hw).trans le
  cases eq

end Model

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
