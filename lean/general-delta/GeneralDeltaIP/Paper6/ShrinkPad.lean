import GeneralDeltaChallenges.Paper6High
import GeneralDeltaIP.Paper6.ArityReplace
import GeneralDeltaIP.Paper1.PriceCode
import GeneralDeltaIP.BitPrograms.Results

/-! # Adding a zero export row and erasing a site from a dense list -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin
open PathTest (points)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {h m n v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

theorem padInput {src : Ω → Value} (data : BitData src (fun i ↦ (B i).data)) :
    BitData src (fun i ↦ (B i).pad.data) := by
  have arg := bitData_iff.mp data
  refine bitData_iff.mpr (Binary.map arg.fst.fst arg fun F d ↦ ?_)
  have dim : SP F (fun i ↦ .idx (n i)) := d.fst.snd.fst
  have z : SP F (fun i ↦ .integerVector (0 : Fin (n i) → ℤ)) := by
    refine dim.vector fun _ _ _ ↦ ?_
    exact (Run.zeroQ _).congr fun _ ↦ by simp
  have a : SP F (fun i ↦ .integerMatrix (B i).exportRows) := d.snd
  refine d.fst.both ((S1.Slice.prepend z a).congr fun i ↦ ?_)
  refine congrArg (Value.vec (m i+1)) (funext ?_)
  intro j
  cases j using Fin.cases
  · simp [Input.pad,Value.integerVector,Value.rats]
  · simp [Input.pad,Value.integerVector,Value.rats]

namespace Drop

theorem number {v : ℕ} {a b : Big v} (ne : b ≠ a) (x : Big v) :
    (fold ne x).val = if (route a b x).val < a.val then (route a b x).val else
      (route a b x).val - 1 := by
  rw [← image ne x]
  unfold Fin.succAbove
  split <;> simp only [Fin.lt_def,Fin.val_succ,Fin.coe_castSucc] at * <;> split <;> omega

variable {a b x : ∀ i, Big (v i)}

theorem foldCode (ne : ∀ i, b i ≠ a i)
    (ca : SP E (fun i ↦ .idx (a i).val)) (cb : SP E (fun i ↦ .idx (b i).val))
    (cx : SP E (fun i ↦ .idx (x i).val)) : SP E (fun i ↦ .idx (fold (ne i) (x i)).val) := by
  have r : SP E (fun i ↦ .idx (route (a i) (b i) (x i)).val) := by
    refine ((cx.eq ca).ite cb cx).congr fun i ↦ ?_
    simp only [route,Fin.val_inj]
    split <;> rfl
  refine ((r.lt ca).ite r (r.sub (Run.const E 1))).congr fun i ↦ ?_
  rw [number]
  split <;> rfl

theorem listCode (ne : ∀ i, b i ≠ a i)
    (ca : SP E (fun i ↦ .idx (a i).val)) (cb : SP E (fun i ↦ .idx (b i).val))
    {f : ∀ i, Fin (n i) → Big (v i)} (cf : SP E (fun i ↦ points (f i))) :
    SP E (fun i ↦ points (fold (ne i) ∘ f i)) := by
  refine cf.len.vec fun D l j ↦ ?_
  exact foldCode (x := fun i : Steps n ↦ f i.1 i.2) (fun i ↦ ne i.1)
    (ca.pull l) (cb.pull l) ((cf.pull l).get (i := fun i ↦ i.2) j)

end Drop

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
