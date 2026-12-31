import GeneralDeltaChallenges.Terminals
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {t : Ω → ℕ} {B : ∀ i, Trio (t i)}

private theorem activeCode (data : SP E (fun i ↦ .integerMatrix (B i)ᵀ)) :
    SP E (fun i ↦ .mask (active (B i))) := by
  have src : SP E (fun i ↦ .mat (overQ (B i)ᵀ)) := data
  refine src.len.mask fun F l v ↦ ?_
  have a := (src.pull l).line v
  refine (a.len.any (R := fun i j ↦ B i.1 j i.2 ≠ 0) ?_).iff fun _ ↦ by simp [active]
  intro G p j
  exact (((a.pull p).entry j).eqQ (Run.zeroQ G)).neg.iff fun _ ↦ by simp [overQ]

private theorem negativeCode (data : SP E (fun i ↦ .integerMatrix (B i)ᵀ))
    {v : ∀ i, Fin (t i)} (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide (negative (B i) (v i)))) := by
  have src : SP E (fun i ↦ .mat (overQ (B i)ᵀ)) := data
  have mask := activeCode (B := B) data
  refine (mask.len.any (R := fun i a ↦ a ∈ active (B i) ∧
    (∀ b ∈ active (B i), a ≤ b) ∧ a ≠ v i ∧ ∃ j, B i j a ≠ 0 ∧ B i j a = B i j (v i)) ?_).iff
    fun _ ↦ Iff.rfl
  intro F l a
  have first := (mask.len.pull l).all (R := fun (i : Steps t) b ↦
    b ∈ active (B i.1) → i.2 ≤ b) fun _ p b ↦
      (((mask.pull (p.trans l)).mem b).imp ((a.pull p).le b)).iff fun _ ↦ Iff.rfl
  refine ((mask.pull l).mem a).conj (first.conj ((a.eqFin (key.pull l)).neg.conj
    (Q := fun _ _ ↦ True) ?_))
  have x := (src.pull l).line a
  have y := (src.line key).pull l
  refine x.len.any (R := fun i j ↦ B i.1 j i.2 ≠ 0 ∧ B i.1 j i.2 = B i.1 j (v i.1)) ?_
  intro G p j
  have z := (x.pull p).entry j
  exact ((z.eqQ (Run.zeroQ G)).neg.conj (z.eqQ ((y.pull p).entry j))).iff
    fun _ ↦ by simp [overQ]

theorem listsCode : Lists := by
  intro Ω E n t A size data
  have src : SP E (fun i ↦ .mat (overQ (A i)ᵀ)) := data
  refine size.vec fun F l i ↦ ?_
  let B (w : Steps n) := rows (A w.1) w.2
  have trio : SP F (fun w ↦ .integerMatrix (B w)ᵀ) := by
    change SP F (fun w ↦ .mat (overQ (B w)ᵀ))
    refine (src.len.pull l).vec fun _ p v ↦ ?_
    have x := (src.pull (p.trans l)).line v
    refine (Run.const _ 3).vector fun G r j ↦ ?_
    exact (x.pull r).entry ((Run.const G 3).packIndex (i.pull (r.trans p)) j)
  have mask := activeCode (B := B) trio
  refine mask.both (mask.len.mask fun _ p v ↦ ?_)
  exact (negativeCode (B := fun w ↦ B w.1) (trio.pull p) v).iff fun _ ↦ by simp [B]

end GroupOptimization.GeneralDeltaIP.Terminals
