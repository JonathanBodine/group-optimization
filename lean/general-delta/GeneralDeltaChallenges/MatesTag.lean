import GeneralDeltaChallenges.MatesBlocks

/-! # Primary labels of a matching -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def starts (M : Matching n) (i : Label n) :=
  primary M i ∧ ¬∃ j : Fin n, j.succ = i.1 ∧ primary M (j.castSucc,i.2)

def heads (M : Matching n) : Set (Label n) := {i | starts M i}

def StartCount : Prop :=
  ∀ {n b : ℕ} (M : Matching n) (B : Blocks M b),
    Set.InjOn B.key (heads M) ∧ (heads M).ncard ≤ b

def position (M : Matching n) (B : Blocks M b) (i : Label n) :=
  (B.key i,i.2,B.sign (B.key i))

def pairTag (M : Matching n) (B : Blocks M b) (i : First M) :=
  (position M B i.val,position M B (M.mate i.val),decide (starts M i.val))

structure Aligned (M : Matching n) (N : Matching m) (g : Label n → Label m) : Prop where
  ordered : ∀ u v, index u < index v → index (g u) < index (g v)
  side : ∀ u, (g u).2 = u.2
  paired : ∀ u, g (M.mate u) = N.mate (g u)
  anchored : heads N ⊆ Set.range g

def Extend : Prop :=
  ∀ {n m b : ℕ} (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
    (e : First M → First N), (heads M).ncard = (heads N).ncard →
    (∀ i j : First M, index i.val < index j.val → index (e i).val < index (e j).val) →
    (∀ i, pairTag M B i = pairTag N D (e i)) →
      ∃ g, Aligned M N g ∧ ∀ i : First M, g i.val = (e i).val

end GroupOptimization.GeneralDeltaIP.Mates
