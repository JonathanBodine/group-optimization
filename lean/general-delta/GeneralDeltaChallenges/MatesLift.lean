import GeneralDeltaChallenges.MatesTag

/-! # Order on a full matching from order on the primary labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

structure Lift (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
    (g : Label n → Label m) : Prop where
  primary_iff : ∀ i, primary N (g i) ↔ primary M i
  monotoneOnFirst : ∀ i j, primary M i → primary M j → index i < index j → index (g i) < index (g j)
  respect : ∀ i, g (M.mate i) = N.mate (g i)
  color : ∀ i, position M B i = position N D (g i)
  head : ∀ i, starts M i → starts N (g i)

def Lifting : Prop :=
  ∀ {n m b : ℕ} (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
    (e : First M → First N),
    (∀ i j : First M, index i.val < index j.val → index (e i).val < index (e j).val) →
    (∀ i, pairTag M B i = pairTag N D (e i)) →
      ∃ g, Lift M N B D g ∧ ∀ i : First M, g i.val = (e i).val

def FullOrder : Prop :=
  ∀ {n m b : ℕ} (M : Matching n) (N : Matching m) (B : Blocks M b) (D : Blocks N b)
    (g : Label n → Label m), Lift M N B D g →
    ∀ u v, index u < index v → index (g u) < index (g v)

end GroupOptimization.GeneralDeltaIP.Mates
