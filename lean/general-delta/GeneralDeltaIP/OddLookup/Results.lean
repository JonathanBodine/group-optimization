import GeneralDeltaChallenges.OddCode
import GroupOptimization.Tape.Tables
import GeneralDeltaIP.ForestParentCode.Results

/-! # Using rational arithmetic for fixed finite tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

theorem constant {Ω : Type} (E : Env Ω) (q : ℚ) : SP E (fun _ ↦ .rat q) := by
  have h : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  exact ((Run.literalInt E q.num).divQ (Run.const E q.den).castQ
    (fun _ ↦ h)).congr fun _ ↦ congrArg Value.rat (Rat.num_div_den _)

theorem lookUp : LookUp := by
  intro Ω E S x data hx f
  let key : Ω → S := fun i ↦ ⟨x i,hx i⟩
  refine Run.finiteBranch (key := key) (body := fun a _ ↦ .rat (f a))
    (fun a ↦ ?_) (fun a ↦ constant E (f a))
  exact (data.eqQ (constant E a)).iff (fun _ ↦ ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩)

end GroupOptimization.GeneralDeltaIP.OddPivot
