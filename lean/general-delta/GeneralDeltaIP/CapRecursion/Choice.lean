import GeneralDeltaChallenges.CapRecursion
import GeneralDeltaIP.CutPrice.Compile
import GeneralDeltaIP.FiberCode.Branch

/-! # Reading the leading bit of a decomposition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {J : Ω → Base} {P Q : Encoding} {D g : ℕ}

theorem withExtra (I : ∀ i, Box (J i).n) (c : ∀ i, Fin (J i).n → ℤ)
    (h : ∀ i, (J i).Ready P D g) (run : BasePricingAt Q D g)
    {Ξ : Type} (π : Ξ → Ω)
    (a : ∀ i, {z // Q (J (π i)).n (rowSpace (J (π i)).T) z})
    (extra : Binary (fun i ↦ (J (π i)).input (I (π i)) (c (π i))) (fun i ↦ (a i).val)) :
    Procedure (fun i ↦ (J (π i)).input (I (π i)) (c (π i)))
      (fun i ↦ (J (π i)).optimal (I (π i)) (c (π i))) := by
  obtain ⟨q,d,e,solve⟩ := run
  let s := fun i ↦ (J (π i)).input (I (π i)) (c (π i))
  have arg : Binary s s := Binary.arg _ _
  have call : Binary s (fun i ↦ ((J (π i)).replace (a i).val).input (I (π i)) (c (π i))) :=
    arg.fst.pair (arg.snd.fst.pair (extra.pair arg.snd.snd.snd))
  exact Procedure.pre ⟨q,d,e,fun i ↦ solve ((J (π i)).replace (a i).val)
    ⟨(h (π i)).full,(h (π i)).cap,(h (π i)).order,(a i).property⟩ (I (π i)) (c (π i))⟩ call

theorem choicePrice : ChoicePrice := by
  intro P Q D g left right
  apply Base.compile
  intro Ω J h I c
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  refine tagged (A := fun i ↦ {z // P (J i).n (rowSpace (J i).T) z})
    (B := fun i ↦ {z // Q (J i).n (rowSpace (J i).T) z}) (fun _ ↦ Subtype.val)
    (fun _ ↦ Subtype.val) arg.snd.snd.fst ?_ (withExtra I c h left) (withExtra I c h right)
  intro i
  rcases (h i).display with ⟨z,eq,hz⟩ | ⟨z,eq,hz⟩
  · exact .inl ⟨⟨z,hz⟩,eq⟩
  exact .inr ⟨⟨z,hz⟩,eq⟩

end GroupOptimization.GeneralDeltaIP.Gain.Cut
