import GeneralDeltaChallenges.TransportMinor
import GeneralDeltaChallenges.CyclicTest

/-! # Identifying boundary vertices and summing their coefficients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def restrictTo (p : M → N) (T : Relations.Rel E M) : Relations.Rel E N :=
  T.comap (boundaryMap E (Replication.read (ZMod 2) p))

def push [Fintype M] [Fintype N] (p : M → N) :=
  (LinearMap.toMatrix' (Replication.read (ZMod 2) p)).vecMulLinear

def PushDot : Prop :=
  ∀ {M N : Type} [Fintype M] [Fintype N] (p : M → N) (x : Bits M) (y : Bits N),
    push p x ⬝ᵥ y = x ⬝ᵥ Replication.read (ZMod 2) p y

def PushDual : Prop :=
  ∀ {E M N : Type} [Fintype E] [Fintype M] [Fintype N] (p : M → N)
    (T : Relations.Rel E M),
    dual (restrictTo p T) = gaps (dual T) (push p)

def PushPairs : Prop :=
  ∀ {M N : Type} [Fintype M] [Fintype N] (p : M → N) (U : Space M),
    Generated U → Generated (U.map (push p))

def PushRepair : Prop :=
  ∀ {E M N : Type} [Fintype E] [Fintype M] [Fintype N] (p : M → N)
    (T : Relations.Rel E M) (k : ℕ),
    repair T k → repair (gaps T (push p)) k

def RestrictVertex : Prop :=
  ∀ {E M N : Type} [Fintype E] [Fintype M] [Fintype N] (p : M → N)
    (T : Relations.Rel E M) (k : ℕ),
    repair (dual T) k → repair (dual (restrictTo p T)) k

end GroupOptimization.GeneralDeltaIP.Exterior
