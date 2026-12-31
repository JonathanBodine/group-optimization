import GeneralDeltaIP.LabelRec.Combine
import GeneralDeltaIP.LabelRec.Induction
import GeneralDeltaIP.Catalogue.Results

/-! # Testing the ordinary candidate and exploring the price branch -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

theorem oneProposal (search : OnCut g r) {p : ∀ i, Proposal (Fin (n i))}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (data : Binary src (fun i ↦ (p i).encode (Numbering.fin (n i))))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (matchesPrice (G i) (A i) (p i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  refine answerPair (fun i Y ↦ (p i).set = Y)
    (fun i ↦ goodPrice (G i) (A i) (p i).price) arg ?_ (onPrice search arg data.snd size pack)
  obtain ⟨a,ok,out⟩ := directCode (S := fun i ↦ (p i).set) arg data.fst
  refine ⟨a,fun i ↦ ⟨(ok i).1,?_⟩,out⟩
  rintro Y h rfl
  exact (ok i).2 h

theorem optimize (search : OnCut g r)
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, optimal (G i) (A i) (L i) (w i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨k,p,find,data⟩ := findCode g r (w := w) arg.fst pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst.fst data fun _ d ↦ d.len
  have combine := answerTable (m := k) (fun i j ↦ matchesPrice (G i) (A i) (p i j)) arg count
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst.fst (items.pair key.snd)
    (z := fun i ↦ (p i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨b,ok,out⟩ := combine (oneProposal search base item (fun i ↦ size i.1) (fun i ↦ pack i.1))
  exact ⟨b,fun i ↦ finish _ _ _ _ _ _ (size i) (find i) (ok i),out⟩

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
