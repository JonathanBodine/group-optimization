import GeneralDeltaIP.LaminarRun.Basic

/-! # Bounding the length of both refinements by exclusion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem run : Run := by
  intro I J _ _ f m n ok done step t
  induction t with
  | zero =>
    intro R P spl start
    exact .inl ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ t ih =>
    intro R P spl start
    by_cases stop : done R P
    · right
      refine ⟨R,P,⟨spl,?_,?_,by simp,by simp⟩,start,stop⟩
      · exact ⟨Set.Subset.rfl,fun A ha ↦ ⟨⟨A,ha,Set.Subset.rfl⟩,by simp⟩⟩
      exact Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨p,taken',keep⟩ := step R P spl start stop
    have adv := advance p R P t spl taken'
    rcases ih _ _ (division p P spl).1 keep with walk'|⟨S,Q,h,good,fin⟩
    · exact .inl (adv.1 walk')
    exact .inr ⟨S,Q,adv.2 S Q h,good,fin⟩

end GroupOptimization.GeneralDeltaIP.Laminar
