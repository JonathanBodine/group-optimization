import GeneralDeltaChallenges.GridBounds

/-! # Preserving excluded minors under bounded changes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Replication

def repeated {K E : Type} [Field K] (U : Submodule K (E → K)) (r : ℕ) :
    Submodule K (Fin r × E → K) :=
  ⨅ i : Fin r, U.comap (read K (Prod.mk i))

def Packing : Prop :=
  ∀ n r : ℕ, 1 ≤ r → ∃ f : Fin r × Edge n → Edge (r*(n+1)-1),
    Injective f ∧ copies (gradient (r*(n+1)-1)) f = repeated (gradient n) r

def GoodBlock : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (r : ℕ)
    (V : Submodule K (Fin r × E → K)), 2 * distance (repeated U r) V < r → HasMinor V U

def TransferMinor : Prop :=
  ∀ {K E F : Type} [Field K] [Fintype E] [Fintype F]
    (U V : Submodule K (E → K)) (X : Submodule K (F → K)),
      HasMinor U X → ∃ Y : Submodule K (F → K), HasMinor V Y ∧ distance X Y ≤ distance U V

def PreserveGrid : Prop :=
  ∀ {E : Type} [Fintype E] (U V : Submodule (ZMod 2) (E → ZMod 2)) (n r : ℕ),
    2 * distance U V < r → HasMinor U (gradient (r*(n+1)-1)) → HasMinor V (gradient n)

def NearbyWidth : Prop :=
  ∀ {K E : Type} [Field K] [Fintype E] (U V : Submodule K (E → K)),
    branchWidth U ≤ branchWidth V + 2 * distance U V

end GroupOptimization.GeneralDeltaIP.Grid
