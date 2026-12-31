import GeneralDeltaIP.LabelRec.Cuts
import GeneralDeltaIP.AnswerTable.Results

/-! # Optimizing over cuts in response to a good price -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

theorem onPrice (search : OnCut g r) {v : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (prices : Binary src (fun i ↦ (Numbering.fin (n i)).weights (v i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (goodPrice (G i) (A i) (v i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨k,a,legal,hit,data⟩ := cuts r arg prices pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst.fst data fun _ d ↦ d.len
  have combine := answerTable (m := k) (fun i j ↦ agrees (a i j)) arg count
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst.fst (items.pair key.snd)
    (z := fun i ↦ (a i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨b,ok,out⟩ := combine (search base item (fun i ↦ size i.1) (fun i ↦ pack i.1)
    (fun i ↦ legal i.1 i.2))
  exact ⟨b,fun i ↦ ⟨(ok i).1,fun Y h good ↦ (ok i).2 Y h (hit i Y h good)⟩,out⟩

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
