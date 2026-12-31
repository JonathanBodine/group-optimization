import GeneralDeltaIP.RegularPricing.Uniform
import GeneralDeltaIP.RegularPricing.Modulus
import GeneralDeltaIP.RegularFactor.Results

/-! # Exact pricing with a cap-one equation space

The solver chooses the modulus, builds the product table, and handles
all subsequent costs and fixes. Only the assumptions on the original
algebraic data remain.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine TrimodularIP.Margin

theorem regularFactor : RegularFactor :=
  regularFactorOfTable factorTable

theorem regularPricing : RegularPricing := by
  intro R M g B d hB hd
  apply uniformExact_of_families
  intro Ω J good
  let K := fun i ↦ (J i).tune B d
  have factor := regularFactor K R (modulus R g B d) g fun i ↦
    ⟨(good i).rank,(good i).tuned_pos hB,(good i).tuned_le,
     (good i).order,(good i).full,(good i).regular⟩
  obtain ⟨q,d₁,e₁,run⟩ := exactPricing K R M (fun i ↦ (good i).tuned_good hB hd) factor
  let X := Σ i, Box (J i).n × (Fin (J i).n → ℤ)
  let src := fun i : X ↦ (J i.1).query i.2.1 i.2.2
  have arg : Binary src src := Binary.arg _ _
  have tuned := Task.tuneCode (K := fun i : X ↦ J i.1) R g B d
    (fun i ↦ (good i.1).rank) (fun i ↦ (good i.1).order) arg.fst
  have call : Procedure (fun i : X ↦ (K i.1).query i.2.1 i.2.2)
      (fun i ↦ (J i.1).optimal i.2.1 i.2.2) :=
    ⟨q,d₁,e₁,fun i ↦ run _ _ _⟩
  obtain ⟨p,s,t,solve⟩ := call.pre (tuned.pair arg.snd)
  exact ⟨p,s,t,fun i I c ↦ solve ⟨i,I,c⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
