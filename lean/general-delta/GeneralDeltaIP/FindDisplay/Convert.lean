import GeneralDeltaChallenges.FindDisplay
import GeneralDeltaIP.Preprocess.Results

/-! # Computing a new display from the equation matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

namespace Base

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base} {I : ∀ i, Box (J i).n}
  {c : ∀ i, Fin (J i).n → ℤ}

theorem request (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Binary src (fun i ↦ matrixRequest (J i).T (J i).extra) :=
  arg.fst.pair ((Act.len arg.snd.snd.snd.snd.snd).pair
    (arg.snd.fst.fst.pair arg.snd.snd.fst))

theorem priceFrom {P Q : Encoding} {D g : ℕ}
    (h : ∀ i, (J i).Ready P D g) (compute : ConvertAt P Q D)
    (solve : BasePricingAt Q D g) (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Procedure src (fun i ↦ (J i).optimal (I i) (c i)) := by
  obtain ⟨p,s,t,run⟩ := compute
  have found : Procedure src (fun i ↦ Q (J i).n (rowSpace (J i).T)) :=
    Procedure.pre ⟨p,s,t,fun i ↦ run _ _ (h i).full (h i).cap (h i).display⟩ (request arg)
  obtain ⟨z,code,valid⟩ := Procedure.iff_binary.mp found
  have ready : Binary src (fun i ↦ ((J i).replace (z i)).input (I i) (c i)) :=
    arg.fst.pair (arg.snd.fst.pair (code.pair arg.snd.snd.snd))
  obtain ⟨q,d,e,call⟩ := solve
  exact Procedure.pre ⟨q,d,e,fun i ↦ call ((J i).replace (z i))
    ⟨(h i).full,(h i).cap,(h i).order,valid i⟩ (I i) (c i)⟩ ready

end Base

theorem convertPricing : ConvertPricing := by
  intro P Q D g compute solve
  exact Base.compile fun J h I c ↦
    Base.priceFrom (J := J) (I := I) (c := c) h compute solve (Binary.arg _ _)

end GroupOptimization.GeneralDeltaIP.Gain
