import GeneralDeltaChallenges.CliqueStars
import GeneralDeltaChallenges.FlagLaws

/-! # The local obstruction at three previously unused coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

def Fano : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (a b c p q r x : ι),
    (∀ u v w : ZMod 2, ∃ z ∈ U, z a = u ∧ z b = v ∧ z c = w) →
    (∀ z ∈ U, z p = z a + z b ∧ z q = z b + z c ∧ z r = z a + z c ∧
      z x = z a + z b + z c) → ¬ Regular U

end GroupOptimization.GeneralDeltaIP.Clique
