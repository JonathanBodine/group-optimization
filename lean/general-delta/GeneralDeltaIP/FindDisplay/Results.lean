import GeneralDeltaIP.FindDisplay.Convert

/-! # From a nearby display to the original binary optimization problem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

namespace Base

def usingBlock (J : Base) (B : Block J.n) : Comparison :=
  ⟨J.n,J.h,B.h,J.L,J.T,J.f,B.T⟩

theorem blockCode {Ω : Type} {src : Ω → Value} {J : Ω → Base}
    {B : ∀ i, Block (J i).n} {I : ∀ i, Box (J i).n} {c : ∀ i, Fin (J i).n → ℤ}
    (he : ∀ i, (J i).extra = (B i).input)
    (arg : Binary src (fun i ↦ (J i).input (I i) (c i))) :
    Binary src (fun i ↦ ((J i).usingBlock (B i)).encoded (B i).extra (I i) (c i)) := by
  have block : Binary src (fun i ↦ (B i).input) := arg.snd.snd.fst.congr he
  exact (arg.fst.pair (arg.snd.fst.pair (block.fst.pair arg.snd.snd.snd))).pair block.snd

theorem useBlock {E : Encoding} {D C g k : ℕ} {above : Bool} (le : D ≤ C)
    (run : ∃ (q : ICode) (d e : ℕ), ∀ (F : Comparison) (z : Value), F.Close E C g k z →
      (above = true → rowSpace F.H ≤ rowSpace F.T) →
      ∀ (I : Box F.n) (c : Fin F.n → ℤ),
        let x := F.encoded z I c
        Runs q d e (cost x) x (F.optimal I c)) :
    BasePricingAt (nearby above E C k) D g := by
  obtain ⟨q,d,e,run⟩ := run
  apply compile
  intro Ω J h I c
  choose B eq ready close inc using fun i ↦ (h i).display
  have arg := blockCode (J := J) (I := I) (c := c) eq (Binary.arg _ _)
  refine Procedure.pre ⟨q,d,e,fun i ↦ run ((J i).usingBlock (B i)) (B i).extra ?_
    (inc i) (I i) (c i)⟩ arg
  exact ⟨(h i).full,(h i).cap.trans le,(h i).order,(ready i).full,(ready i).cap,close i,
    (ready i).display⟩

end Base

theorem useNearby : UseNearby := by
  rintro E D C g k le ⟨q,d,e,run⟩
  exact Base.useBlock le ⟨q,d,e,fun F z h _ ↦ run F z h⟩

end GroupOptimization.GeneralDeltaIP.Gain
