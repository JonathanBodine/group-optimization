import GeneralDeltaIP.PolynomialStable.Branch
import GeneralDeltaIP.PolynomialStable.Price
import GeneralDeltaIP.PolynomialStable.Finish

/-! # A uniform optimizer for polynomially labelled stable sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Polynomial

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Labelled (agrees matchesPrice succeeds sound extend)
open PolyHit

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Finset (Fin (n i)) → Prop}
    {w : ∀ i, Fin (n i) → ℤ} {r g d : ℕ}

theorem oneProposal (search : OnCut g d r) {p : ∀ i, Proposal (Fin (n i))}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (data : Binary src (fun i ↦ (p i).encode (Numbering.fin (n i))))
    (ht : Tests src L) (identity : Binary src src) (size : ∀ i, Checkable g d (L i)) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (matchesPrice (G i) (A i) (p i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  refine answerPair (fun i Y ↦ (p i).set = Y)
    (fun i ↦ goodPrice (G i) (A i) (p i).price) arg ?_ (onPrice search arg data.snd ht size pack)
  obtain ⟨a,ok,out⟩ := directCode (S := fun i ↦ (p i).set) arg ht identity data.fst
  refine ⟨a,fun i ↦ ⟨(ok i).1,?_⟩,out⟩
  rintro Y h rfl
  exact (ok i).2 h

theorem optimize (search : OnCut g d r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (ht : Tests src L) (size : ∀ i, Checkable g d (L i)) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, optimal (G i) (A i) (L i) (w i) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨k,p,find,data⟩ := findCode g d r (w := w) arg pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst data fun _ d ↦ d.len
  have combine := answerTable (L := L) (m := k) (fun i j ↦ matchesPrice (G i) (A i) (p i j)) arg count
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (p i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨b,ok,out⟩ := combine (oneProposal search base item (ht.seq Sigma.fst key.fst) key (fun i ↦ size i.1) (fun i ↦ pack i.1))
  exact ⟨b,fun i ↦ finish _ _ _ _ _ _ (size i) (find i) (ok i),out⟩

private theorem fromCut (h : OnCut g d r) : SolveAt g d r := by
  intro Ω src n G A L w arg ht size pack
  obtain ⟨b,ok,out⟩ := optimize h (bitData_iff.mp arg) ht size pack
  exact ⟨b,ok,bitData_iff.mpr out⟩

theorem pricing : Pricing := by
  intro g d r
  induction r with
  | zero => exact fromCut (emptyCut g d)
  | succ r ih => exact fromCut (cutStep ih)

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial
