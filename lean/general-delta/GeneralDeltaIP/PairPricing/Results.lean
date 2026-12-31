import GeneralDeltaIP.PairPricing.Call
import GeneralDeltaIP.BlockRead.Results
import GeneralDeltaIP.PairBest.Results
import GeneralDeltaIP.PanelBest.Results

/-! # Pricing disjoint equation blocks with a common group target -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

theorem Duo.solve {Ω : Type} {J : Ω → Base} {E F : Encoding} {D g : ℕ}
    (first : BasePricingAt E D g) (second : BasePricingAt F D g)
    (h : ∀ i, (J i).Ready (productDisplay E F D) D g)
    (I : ∀ i, Box (J i).n) (c : ∀ i, Fin (J i).n → ℤ) :
    Procedure (fun i ↦ (J i).input (I i) (c i)) (fun i ↦ (J i).optimal (I i) (c i)) := by
  choose A data space ready using fun i ↦ (h i).display
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have parts : Binary src (fun i ↦ (A i).input) := arg.snd.snd.fst.congr data
  obtain ⟨u,code,read⟩ := Duo.targets (fun i ↦ (h i).full) space arg parts
  let m := fun i ↦ (J i).L.m
  have a := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have run := Duo.bothCalls (J := fun i : Steps m ↦ J i.1) (A := fun i ↦ A i.1)
    (u := fun i ↦ u i.1) (j := fun i ↦ i.2) (I := fun i ↦ I i.1) (c := fun i ↦ c i.1)
    first second (fun i ↦ ready i.1) (fun i ↦ (h i.1).order)
    (fun i ↦ space i.1) (fun i ↦ read i.1) a.fst (a.fst.seq (parts.pull Sigma.fst))
    (fun d ↦ a.fst.seq ((code d).pull Sigma.fst)) a.snd
  have size : Binary src (fun i ↦ .idx (m i)) := Act.len arg.snd.snd.snd.fst.fst
  obtain ⟨ys,items,hy⟩ := Procedure.tab
    (p := fun i j ↦ Duo.Offer (J i) (A i) (I i) (c i) j) size run
  have best := Panel.bestCode (c := c) (v := ys) arg.fst arg.snd.snd.snd.snd.snd items
    fun i j ↦ (hy i j).candidate
  exact best.mono fun i _ hb ↦ Duo.combine (hy i) hb

theorem pairPricing : PairPricing := by
  intro E F D g first second
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (a : A) : ∃ J : Base, J.Ready (productDisplay E F D) D g ∧
      ∃ (I : Box J.n) (c : Fin J.n → ℤ),
        ¬ Runs a.1 a.2.1 a.2.2 (cost (J.input I c)) (J.input I c) (J.optimal I c) := by
    by_contra h
    exact bad ⟨a.1,a.2.1,a.2.2,fun J hj I c ↦ not_not.mp fun hf ↦ h ⟨J,hj,I,c,hf⟩⟩
  choose J h I c hn using failure
  obtain ⟨q,d,e,run⟩ := Duo.solve (J := J) first second h I c
  exact hn (q,d,e) (run (q,d,e))

end GroupOptimization.GeneralDeltaIP.Gain
