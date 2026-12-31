import GeneralDeltaChallenges.SignalEnds

/-! # A forbidden routing of endpoint equalities -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

structure Routing (n k : ℕ) where
  left : Set (Fin n)
  right : Set (Fin n)
  src : Fin k → Fin (n+1)
  dst : Fin k → Fin (n+1)
  first : StrictMono src
  last : StrictMono dst

def meets (D : Routing n k) (v : Bits (Label n)) :=
  (∀ i ∈ D.left, v (i.castSucc,false) = v (i.succ,false)) ∧
  (∀ i ∈ D.right, v (i.castSucc,true) = v (i.succ,true)) ∧
    ∀ u, v (D.src u,false) = v (D.dst u,true)

def solves [Fintype T] (P : Road n S T) (D : Routing n k) :=
  (∀ z, ∃ x, meets D (ends P x z) ∧ evaluate P.out x = 0) ∧
    ∀ x, meets D (ends P x 0) → x = 0

def EndCondition : Prop :=
  ∀ {n k : ℕ} {S T : Type} [Fintype T] (P : Road n S T) (D : Routing n k) x z,
    finish (offset P) (joinEnds D.left D.right D.src D.dst) x z ↔ meets D (ends P x z)

def NoRouting : Prop :=
  ∀ {n k : ℕ} {S T : Type} [Fintype T] (P : Road n S T) (D : Routing n k),
    path P → admissible P → k < n+1 → ¬solves P D

end GroupOptimization.GeneralDeltaIP.Signal
