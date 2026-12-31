import GeneralDeltaChallenges.BasePricing
import TrimodularIP.SearchCode.Compose

/-! # Compiling supplementary input for any pricing routine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

/-- An encoding change preserves the equation space and leaves the
right hand side, prices, pins and labelling untouched. -/
def Preprocess (E F : Encoding) :=
  ∀ {Ω : Type} {src : Ω → Value} (n : Ω → ℕ) (X : ∀ i, Submodule ℚ (Fin (n i) → ℚ))
    (x : Ω → Value), (∀ i, E (n i) (X i) (x i)) →
    Binary src (fun _ ↦ Seed.seed true) → Binary src x →
      ∃ z, (∀ i, F (n i) (X i) (z i)) ∧ Binary src z

namespace Base

def replace (J : Base) (z : Value) := { J with extra := z }

theorem preprocess {Ω : Type} {J : Ω → Base} {E F : Encoding} {D g : ℕ}
    (pre : Preprocess E F) (price : BasePricingAt F D g) (h : ∀ i, (J i).Ready E D g)
    (I : ∀ i, Box (J i).n) (c : ∀ i, Fin (J i).n → ℤ) :
    Procedure (fun i ↦ (J i).input (I i) (c i)) (fun i ↦ (J i).optimal (I i) (c i)) := by
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨z,hz,code⟩ := pre _ _ _ (fun i ↦ (h i).display) arg.fst arg.snd.snd.fst
  have call : Binary src (fun i ↦ ((J i).replace (z i)).input (I i) (c i)) :=
    arg.fst.pair (arg.snd.fst.pair (code.pair arg.snd.snd.snd))
  obtain ⟨q,a,b,run⟩ := price
  exact Procedure.pre ⟨q,a,b,fun i ↦ run ((J i).replace (z i))
    ⟨(h i).full,(h i).cap,(h i).order,hz i⟩ (I i) (c i)⟩ call

theorem compile {E : Encoding} {D g : ℕ}
    (h : ∀ {Ω : Type} (J : Ω → Base), (∀ i, (J i).Ready E D g) →
      ∀ (I : ∀ i, Box (J i).n) (c : ∀ i, Fin (J i).n → ℤ),
      Procedure (fun i ↦ (J i).input (I i) (c i)) (fun i ↦ (J i).optimal (I i) (c i))) :
    BasePricingAt E D g := by
  by_contra bad
  let A := ICode × ℕ × ℕ
  have failure (a : A) : ∃ J : Base, J.Ready E D g ∧
      ∃ (I : Box J.n) (c : Fin J.n → ℤ),
        ¬ Runs a.1 a.2.1 a.2.2 (cost (J.input I c)) (J.input I c) (J.optimal I c) := by
    by_contra h
    exact bad ⟨a.1,a.2.1,a.2.2,fun J hj I c ↦ not_not.mp fun hf ↦ h ⟨J,hj,I,c,hf⟩⟩
  choose J ok I c hn using failure
  obtain ⟨p,d,e,run⟩ := h J ok I c
  exact hn (p,d,e) (run (p,d,e))

end Base

theorem Preprocess.price {E F : Encoding} {D : ℕ} (pre : Preprocess E F)
    (h : BasePricing F D) : BasePricing E D :=
  fun g ↦ Base.compile fun J ↦ Base.preprocess (J := J) pre (h g)

end GroupOptimization.GeneralDeltaIP.Gain
