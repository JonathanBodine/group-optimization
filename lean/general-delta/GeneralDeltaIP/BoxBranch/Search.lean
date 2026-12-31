import GeneralDeltaIP.BoxBranch.One
import GeneralDeltaIP.GuessBounds.Results
import GeneralDeltaIP.BoxWinner.Results

/-! # Scanning the bounded guesses and choosing a valid maximum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Clause (Literal)

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    {t w : ∀ i, Fin (n i) → ℤ} {L : ∀ i, Labelling.{0} (n i)} {g r : ℕ}

theorem optimize (arg : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Clause.Packing (signs (C i)) r) :
    ∃ a : ∀ i, Result (n i), (∀ i, correct (C i) (w i) (L i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode) := by
  have dim : Binary src (fun i ↦ .idx (n i)) :=
    Binary.map arg.fst arg.snd.snd.fst fun _ d ↦ d.len
  obtain ⟨m,d,enum,data⟩ := guessCode (C := C) (12 * (g-1)) arg.fst dim arg.snd.fst
  have count : Binary src (fun i ↦ .idx (m i)) := Binary.map arg.fst data fun _ h ↦ h.len
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (Numbering.fin (n i.1)).node.weights (d i.1 i.2))
    fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨t,b,opt,ok,code⟩ := one (d := fun i : Steps m ↦ d i.1 i.2)
    base item (fun i ↦ size i.1) (fun i ↦ pack i.1)
  let v := fun i (j : Fin (m i)) ↦ b ⟨i,j⟩
  have table : Binary src (fun i ↦ results (v i)) := Binary.tab count code
  obtain ⟨a,win,out⟩ := firstCode (v := v) (w := w) arg.fst arg.snd.snd.fst table
  exact ⟨a,fun i ↦ finalize _ _ _ _ (d i) (fun j ↦ t ⟨i,j⟩) (v i) (a i)
    (size i) (enum i) (fun j ↦ opt ⟨i,j⟩) (fun j ↦ ok ⟨i,j⟩) (win i),out⟩

end GroupOptimization.GeneralDeltaIP.Stable.Box
