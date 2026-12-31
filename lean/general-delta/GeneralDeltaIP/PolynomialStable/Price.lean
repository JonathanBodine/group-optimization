import GeneralDeltaIP.PolynomialStable.Table
import GeneralDeltaIP.LabelRec.Cuts

/-! # Finding cuts for a captured optimum -/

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

theorem cuts (r : ℕ) {v : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (prices : Binary src (fun i ↦ (Numbering.fin (n i)).weights (v i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Cut (Fin (n i)),
      (∀ i j, sound (G i) (A i) (a i j)) ∧
      (∀ i Y, accepts (G i) (A i) (L i) Y → goodPrice (G i) (A i) (v i) Y →
        ∃ j, agrees (a i j) Y) ∧
      Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i)) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  obtain ⟨x,ok,masks⟩ := Relax.coreCode (G := G) (A := A) seed arg.snd.fst arg.snd.snd.fst prices
  have facts (i) : Relax.CoreFacts (G i) (A i) (v i) (x i) := by
    obtain ⟨opt,μ,p⟩ := ok i
    exact Relax.persistent _ _ _ _ _ opt p
  have masked := Binary.map seed (prices.pair masks.snd) fun _ d ↦
    maskCode (w := v) (A := fun i ↦ Relax.core (x i)) d.fst d.snd
  obtain ⟨k,a,spec,data⟩ := scanCode trialList r (G := G) seed arg.snd.fst masks.snd masked
    (fun i ↦ Pack.mono (pack i) (facts i).core_sub) (fun i ↦ (facts i).supported)
  refine ⟨k,a,?_,?_,data⟩
  · intro i j ready
    obtain ⟨sub,odd,inside⟩ := (spec i).sound j ready
    exact ⟨sub.trans (facts i).core_sub,odd,inside⟩
  intro i Y h good
  obtain ⟨j,on,eq⟩ := goodCapture _ _ _ _ h.1 h.2.1 good _ (ok i).1 (facts i) _ (spec i)
  have dec : (fun a b : Fin (n i) ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin (n i))) := Subsingleton.elim _ _
  rw [dec] at eq
  exact ⟨j,on,eq.symm⟩

theorem onPrice (search : OnCut g d r) {v : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (prices : Binary src (fun i ↦ (Numbering.fin (n i)).weights (v i)))
    (ht : Tests src L) (size : ∀ i, Checkable g d (L i)) (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ b : ∀ i, Reply (Fin (n i)),
      (∀ i, Answer (G i) (A i) (L i) (w i) (goodPrice (G i) (A i) (v i)) (b i)) ∧
      Binary src (fun i ↦ (b i).encode (Numbering.fin (n i))) := by
  obtain ⟨k,a,legal,hit,data⟩ := cuts r (L := L) arg prices pack
  have count : Binary src (fun i ↦ .idx (k i)) := Binary.map arg.fst data fun _ d ↦ d.len
  have combine := answerTable (m := k) (fun i j ↦ agrees (a i j)) (L := L) arg count
  have key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have base := key.fst.seq (arg.pull Sigma.fst)
  have items := key.fst.seq (data.pull Sigma.fst)
  have item := Binary.map base.fst (items.pair key.snd)
    (z := fun i ↦ (a i.1 i.2).encode (Numbering.fin (n i.1)))
    fun _ d ↦ d.fst.get (i := fun i ↦ i.2) d.snd
  obtain ⟨b,ok,out⟩ := combine (search base item (ht.seq Sigma.fst key.fst) (fun i ↦ size i.1) (fun i ↦ pack i.1)
    (fun i ↦ legal i.1 i.2))
  exact ⟨b,fun i ↦ ⟨(ok i).1,fun Y h good ↦ (ok i).2 Y h (hit i Y h good)⟩,out⟩

end GroupOptimization.GeneralDeltaIP.Stable.Polynomial
