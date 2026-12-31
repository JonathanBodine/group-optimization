import GeneralDeltaIP.PriceProducts.Call
import GeneralDeltaIP.PriceProducts.Split
import GeneralDeltaIP.PairPricing.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals.Product

open Finset Matrix GroupConstrainedIP Gain Gain.Duo Cap
open GroupSFM GroupSFM.Machine Certificates TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base} {A : ∀ i, Duo (J i).n}
  {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ} {X : ∀ i, Finset (Fin (J i).n)}
  {u : ∀ i d, Fin ((A i).part d).h → ℤ} {j : ∀ i, Fin (J i).L.m}
  {E : Encoding} {D g : ℕ}

private def keepSet {n : ℕ} (X : Finset (Fin n)) (d : Bool) := if d then Xᶜ else X

private theorem callPart (d : Bool) (solve : BasePricingAt E D g)
    (ready : ∀ i, Pair E D (X i) (rowSpace (J i).T) (A i))
    (order : ∀ i, (J i).L.m ≤ g)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (parts : Binary src (fun i ↦ (A i).input))
    (target : ∀ d, Binary src (fun i ↦ .integerVector (u i d)))
    (idx : Binary src (fun i ↦ .idx (j i).val)) :
    Procedure src (fun i ↦ (request (J i) (A i) (u i) (j i) d).optimal
      ((A i).box d (I i)) (c i)) := by
  have sel : Binary src (fun i ↦ .mask (keepSet (X i) d)) := by
    cases d
    · exact mask
    change Binary src (fun i ↦ .mask (X i)ᶜ)
    refine Binary.map arg.fst mask fun _ h ↦ h.len.mask fun _ t v ↦ ?_
    exact ((h.pull t).mem v).neg.iff fun _ ↦ Finset.mem_compl.symm
  refine call solve ?_ ?_ (requestCode arg parts target idx d) sel
  · intro i
    have ok : Fits E D (keepSet (X i) d) ((A i).part d) := by
      cases d
      · exact (ready i).left
      exact (ready i).right
    exact ⟨ok.full,ok.cap,order i,ok.data⟩
  intro i
  have off (v : Fin (J i).n → ℤ) : On (keepSet (X i) d) ((A i).keep d v) := by
    intro a ha
    cases d <;> simp [keepSet] at ha <;> simp [Duo.keep,(ready i).side_eq,side,ha]
  exact ⟨off _,off _⟩

private theorem offers (solve : BasePricingAt E D g)
    (ready : ∀ i, Pair E D (X i) (rowSpace (J i).T) (A i))
    (order : ∀ i, (J i).L.m ≤ g) (read : ∀ i, Reads (J i) (A i) (u i))
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (parts : Binary src (fun i ↦ (A i).input))
    (target : ∀ d, Binary src (fun i ↦ .integerVector (u i d)))
    (idx : Binary src (fun i ↦ .idx (j i).val)) :
    Procedure src (fun i ↦ Offer (J i) (A i) (I i) (c i) (j i)) := by
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  have empty : Binary src (fun _ ↦ noResult) := no.pair no
  have left := callPart false solve ready order arg mask parts target idx
  have right := callPart true solve ready order arg mask parts target idx
  refine StepCode.dispatch (Y := fun i ↦ Fin (J i).n → ℤ)
    (pack := fun _ ↦ Value.integerVector) left ?_ ?_
  · intro Ξ π v hv good
    refine StepCode.dispatch (Y := fun i ↦ Fin (J (π i)).n → ℤ)
      (pack := fun _ ↦ Value.integerVector) (right.pull π) ?_ ?_
    · intro Λ σ w hw ok
      exact Duo.check (J := fun i ↦ J (π (σ i))) (A := fun i ↦ A (π (σ i)))
        (j := fun i ↦ j (π (σ i))) (u := fun i ↦ u (π (σ i)))
        (fun i ↦ (ready (π (σ i))).support) (fun i ↦ read (π (σ i)))
        (fun i ↦ (ready (π (σ i))).split) ((arg.pull π).pull σ) (hv.pull σ) hw
        (fun i ↦ good (σ i)) ok
    exact fun σ miss ↦ ((empty.pull π).pull σ).result fun i ↦
      (read _).missing (ready _).support true (miss i)
  exact fun π miss ↦ (empty.pull π).result fun i ↦
    (read _).missing (ready _).support false (miss i)

theorem optimize (solve : BasePricingAt E D g)
    (ready : ∀ i, Pair E D (X i) (rowSpace (J i).T) (A i))
    (full : ∀ i, LinearIndependent ℚ (overQ (J i).T).row)
    (order : ∀ i, (J i).L.m ≤ g)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (mask : Binary src (fun i ↦ .mask (X i)))
    (parts : Binary src (fun i ↦ (A i).input)) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  obtain ⟨u,code,read⟩ := Duo.targets full (fun i ↦ (ready i).split) arg parts
  let m := fun i ↦ (J i).L.m
  have a := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  have run := offers (J := fun i : Steps m ↦ J i.1) (A := fun i ↦ A i.1)
    (X := fun i ↦ X i.1) (u := fun i ↦ u i.1) (j := fun i ↦ i.2)
    (I := fun i ↦ I i.1) (c := fun i ↦ c i.1)
    solve (fun i ↦ ready i.1) (fun i ↦ order i.1) (fun i ↦ read i.1)
    (a.fst.seq (arg.pull Sigma.fst)) (a.fst.seq (mask.pull Sigma.fst))
    (a.fst.seq (parts.pull Sigma.fst)) (fun d ↦ a.fst.seq ((code d).pull Sigma.fst)) a.snd
  have size : Binary src (fun i ↦ .idx (m i)) := Act.len arg.snd.snd.snd.fst.fst
  obtain ⟨ys,items,hy⟩ := Procedure.tab
    (p := fun i j ↦ Duo.Offer (J i) (A i) (I i) (c i) j) size run
  have best := Panel.bestCode (c := c) (v := ys) arg.fst arg.snd.snd.snd.snd.snd items
    fun i j ↦ (hy i j).candidate
  exact best.mono fun i _ hb ↦ Duo.combine (hy i) hb

end GroupOptimization.GeneralDeltaIP.Terminals.Product
