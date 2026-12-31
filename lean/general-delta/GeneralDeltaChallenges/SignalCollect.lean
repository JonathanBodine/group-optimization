import GeneralDeltaChallenges.TimedData

/-! # Silent responses for rectangular tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def ExtractSquare : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → Bits J), detects f →
    ∃ q : I → J, Injective q ∧ detects (fun i j ↦ f i (q j))

def NoSilent : Prop :=
  ∀ {I J S T : Type} [Fintype I] [Fintype J] [Nonempty I] (A : Chart I J S T),
    valid A → detects A.entry → ¬silent A

def collect [Fintype I] (p : I → R) (w : Bits I) : Bits R :=
  fun r ↦ ∑ i, if p i = r then w i else 0

def Collect : Prop :=
  ∀ {I R C : Type} [Fintype I] [Fintype R] (p : I → R) (w : Bits I) (f : R → Bits C),
    evaluate f (collect p w) = evaluate (f ∘ p) w

def SplitSum : Prop :=
  ∀ {I J R : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → R) (w : Bits (I ⊕ J)),
    collect (Sum.elim p q) w = collect p (w ∘ Sum.inl) + collect q (w ∘ Sum.inr)

end GroupOptimization.GeneralDeltaIP.Signal
