import GeneralDeltaChallenges.EnvelopeRecovery
import TrimodularIP.BitCode.Collect
import TrimodularIP.SearchCode.Compose

/-! # Choosing any successful child of a search -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Nearby.Node

variable {Ω : Type} {src : Ω → Value} {l : Ω → ℕ}
    {v : ∀ i, Fin (l i) → Value}

theorem collect {P : Ω → Value → Prop} {R : ∀ i, Fin (l i) → Prop}
    (unit : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ .vec (l i) (v i)))
    (ok : ∀ i j, (¬ R i j ∧ v i j = noResult) ∨
      ∃ z, P i (withResult z) ∧ v i j = withResult z)
    (empty : ∀ i, (∀ j, ¬ R i j) → P i noResult) :
    Procedure src P := by
  have shape (i) (j) : ∃ b z, v i j = .pair (.bit b) z ∧
      (b = true → P i (v i j)) ∧ (b = false → ¬ R i j) := by
    rcases ok i j with ⟨no,eq⟩ | ⟨z,hz,eq⟩
    · exact ⟨false,_,eq,fun h ↦ by contradiction,fun _ ↦ no⟩
    exact ⟨true,z,eq,fun _ ↦ eq.symm ▸ hz,fun h ↦ by contradiction⟩
  choose b z eq yes no using shape
  have marked : Binary src (fun i ↦ pack (b i) (z i)) :=
    data.congr fun i ↦ congrArg (Value.vec _) (funext (eq i))
  let C := fun i ↦ ∃ j, b i j = true
  have test : Binary src (fun i ↦ .bit (decide (C i))) :=
    Binary.map unit marked fun _ h ↦ anyCode h
  refine Procedure.branch test ?_ ?_
  · have hx (i : {i // C i}) : ∃ j, b i.val j = true := i.property
    have chosen : Binary (fun i : {i // C i} ↦ src i.val)
        (fun i ↦ v i.val (pick (hx i))) :=
      Binary.map (unit.pull Subtype.val) (marked.pull Subtype.val)
        fun _ h ↦ (pickCode h hx).congr fun i ↦ (eq i.val _).symm
    exact chosen.result fun i ↦ yes i.val _ (pick_spec (hx i))
  have miss : Binary src (fun _ ↦ noResult) :=
    Binary.map unit unit fun F _ ↦ (Run.no F).both (Run.no F)
  exact (miss.pull Subtype.val).result fun i ↦ empty i.val fun j ↦ no i.val j
    (Bool.eq_false_iff.mpr (fun he ↦ i.property ⟨j,he⟩))

end GroupOptimization.GeneralDeltaIP.Envelope
