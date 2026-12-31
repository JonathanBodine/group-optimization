import GeneralDeltaChallenges.RailPlan

/-! # A group with all three roles on the same track -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

def straight : Upper 0 where
  keep := fun i ↦ (0,i)
  support := {i | i.1 = 0}
  start := Fin.elim0
  stop := Fin.elim0
  target := fun i ↦ (0,i)
  encode := fun z i ↦ if i.1 = 0 then z i.2 else 0

theorem one : One := by
  intro T L all
  refine ⟨0,straight,⟨fun i ↦ all _ _,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩,fun _ _ e ↦ congrArg Prod.snd e,
    fun i ↦ Fin.elim0 i,?_,?_,?_,?_,?_⟩
  · funext i
    simp [straight]
  · exact fun z ↦ ⟨fun i hi ↦ ite_eq_right hi,fun i ↦ Fin.elim0 i⟩
  · intro z
    funext i
    simp [straight]
  · rintro x ⟨hs,-⟩
    funext ⟨i,a⟩
    by_cases h : i = 0
    · simp [straight,h]
    · exact (ite_eq_right h).trans (hs (i,a) h).symm
  · intro z a
    fin_cases a <;>
      simp [signal,straight,Fintype.sum_prod_type,
        entry,Laminar.triple,colors,add_comm]

theorem topOf (onOne : One) (onTwo : Two) (onThree : Three) : Top := by
  intro T L ht
  by_cases all : ∀ a b, T a b
  · exact ⟨_,onOne T L all⟩
  by_cases separate : ∀ a b, T a b → a = b
  · exact ⟨_,onThree T L fun a b ↦ ⟨separate _ _,fun e ↦ e ▸ ht.refl _⟩⟩
  push Not at separate
  obtain ⟨v,w,vw,diff⟩ := separate
  have distant : ∃ a, ¬T a v := by
    by_contra! c
    exact all fun a b ↦ ht.trans (c a) (ht.symm (c b))
  obtain ⟨a,av⟩ := distant
  exact ⟨_,onTwo T L ht v w a diff vw av⟩

end GroupOptimization.GeneralDeltaIP.RailPlan
