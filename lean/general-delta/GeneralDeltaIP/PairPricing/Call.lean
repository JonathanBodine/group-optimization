import GeneralDeltaIP.PairPricing.Check
import GeneralDeltaIP.BlockCode.Results

/-! # Independent calls for complementary group targets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Duo

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base} {A : ∀ i, Duo (J i).n}
  {I : ∀ i, Box (J i).n} {c x y : ∀ i, Fin (J i).n → ℤ}
  {u : ∀ i d, Fin ((A i).part d).h → ℤ} {j : ∀ i, Fin (J i).L.m}

theorem callOne {E : Encoding} {D g : ℕ} (d : Bool)
    (solve : BasePricingAt E D g) (ready : ∀ i, ((A i).part d).Ready E D)
    (order : ∀ i, (J i).L.m ≤ g)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (parts : Binary src (fun i ↦ (A i).input))
    (target : ∀ d, Binary src (fun i ↦ .integerVector (u i d)))
    (idx : Binary src (fun i ↦ .idx (j i).val)) :
    Procedure src (fun i ↦ (request (J i) (A i) (u i) (j i) d).optimal
      ((A i).box d (I i)) (c i)) := by
  obtain ⟨q,a,b,run⟩ := solve
  have query := requestCode arg parts target idx d
  refine Procedure.pre ⟨q,a,b,fun i ↦ run (request (J i) (A i) (u i) (j i) d)
    ?_ ((A i).box d (I i)) (c i)⟩ query
  exact ⟨(ready i).full,(ready i).cap,order i,(ready i).display⟩

theorem bothCalls {E F : Encoding} {D g : ℕ}
    (first : BasePricingAt E D g) (second : BasePricingAt F D g)
    (ready : ∀ i, (A i).Ready E F D)
    (order : ∀ i, (J i).L.m ≤ g)
    (space : ∀ i, rowSpace (J i).T = (A i).space)
    (read : ∀ i, Reads (J i) (A i) (u i))
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i)))
    (parts : Binary src (fun i ↦ (A i).input))
    (target : ∀ d, Binary src (fun i ↦ .integerVector (u i d)))
    (idx : Binary src (fun i ↦ .idx (j i).val)) :
    Procedure src (fun i ↦ Offer (J i) (A i) (I i) (c i) (j i)) := by
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  have empty : Binary src (fun _ ↦ noResult) := no.pair no
  have left := callOne false first (fun i ↦ (ready i).left) order arg parts target idx
  have right := callOne true second (fun i ↦ (ready i).right) order arg parts target idx
  refine StepCode.dispatch (Y := fun i ↦ Fin (J i).n → ℤ)
    (pack := fun _ ↦ Value.integerVector) left ?_ ?_
  · intro Ξ π v hv good
    refine StepCode.dispatch (Y := fun i ↦ Fin (J (π i)).n → ℤ)
      (pack := fun _ ↦ Value.integerVector) (right.pull π) ?_ ?_
    · intro Λ σ w hw ok
      exact check (J := fun i ↦ J (π (σ i))) (A := fun i ↦ A (π (σ i)))
        (j := fun i ↦ j (π (σ i))) (u := fun i ↦ u (π (σ i)))
        (fun i ↦ (ready (π (σ i))).support) (fun i ↦ read (π (σ i)))
        (fun i ↦ space (π (σ i))) ((arg.pull π).pull σ) (hv.pull σ) hw
        (fun i ↦ good (σ i)) ok
    exact fun σ miss ↦ ((empty.pull π).pull σ).result fun i ↦
      (read _).missing (ready _).support true (miss i)
  exact fun π miss ↦ (empty.pull π).result fun i ↦
    (read _).missing (ready _).support false (miss i)

end GroupOptimization.GeneralDeltaIP.Gain.Duo
