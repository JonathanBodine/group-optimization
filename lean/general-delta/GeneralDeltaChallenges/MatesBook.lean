import GeneralDeltaChallenges.MatesBase

/-! # A finite description of all marked terminal values -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def paired (M : Matching n) (y : Bits (Label n)) := ∀ i, y (M.mate i) = y i

def balance (w : Label n → Bits (Fin d)) (y : Bits (Label n)) := ∑ i, y i • w i

structure Book (n : ℕ) (S T : Type) (d : ℕ) where
  weight : Label n → Bits (Fin d)
  shift : Label n → Fin d → Bits T → ZMod 2
  report : Fin d → Bits S
  blank : Fin d → Bool

def residual (D : Book n S T d) (v : Bits (Label n)) (t : Fin d) (z : Bits T) :=
  fun i ↦ v i + D.shift i t z

def accepts (M : Matching n) (D : Book n S T d) (v : Bits (Label n)) (t : Fin d) (z : Bits T) :=
  paired M (residual D v t z) ∧ balance D.weight (residual D v t z) = 0

structure Encodes [Fintype T] (P : Road n S T) (M : Matching n) (D : Book n S T d) : Prop where
  skip : ∀ i, ¬primary M i → D.weight i = 0
  zero : ∀ t, D.blank t = true → ∀ i, D.shift i t 0 = 0
  read : ∀ x z, ∃ t, accepts M D (ends P x z) t z ∧ D.report t = evaluate P.out x
  restore : ∀ v t z, accepts M D v t z →
    ∃ x, v = ends P x z ∧ D.report t = evaluate P.out x ∧ (x = 0 → D.blank t = true)

def Weights : Prop :=
  ∀ {n d : ℕ} (M : Matching n) (U : Space (First M)),
    Nat.card ↥(Binary.dual U) ≤ d →
    ∃ w : Label n → Bits (Fin d), (∀ i, ¬primary M i → w i = 0) ∧
      ∀ y : Bits (Label n), balance w y = 0 ↔ (fun i : First M ↦ y i.val) ∈ U

def Encode : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] {n k : ℕ} (P : Road n S T) (M : Matching n),
    (discrepancies P M).ncard ≤ k →
    ∃ D : Book n S T (k * Fintype.card (Bits S)), Encodes P M D

end GroupOptimization.GeneralDeltaIP.Mates
