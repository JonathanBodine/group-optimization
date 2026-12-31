import GeneralDeltaChallenges.FlowGlue
import GeneralDeltaChallenges.FlowFixed

/-! # Breaking uncolored ties between different total key assignments -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns
open GroupSFM GroupSFM.Machine

variable {n s g r : ℕ} {G : Type} [AddCommGroup G]
  {T : Fin s → Menu G} {A : Fin s → Path n} {d : Fin n → ℤ}
  {x y : Pick T} {q : Quote n s} {a : G}

def travel (u v : Triple) := ∑ k, |v k - u k|

def spread (T : Fin s → Menu G) (x : Pick T) :=
  ∑ i, ∑ j, travel ((T i).q (x i)) ((T i).q j)

def recost (M : Menu G) (p : Triple) (b : ℤ) : Menu G :=
  { M with c := fun j ↦ b * M.c j + travel p (M.q j) }

def tilted (T : Fin s → Menu G) (x : Pick T) :=
  fun i ↦ recost (T i) ((T i).q (x i)) (spread T x + 1)

def Separated (A : Fin s → Path n) (T : Fin s → Menu G) (d : Fin n → ℤ) (x : Pick T) :=
  ∀ y, total A T y = d → cost T y ≤ cost T x → ∀ i,
    (T i).q (y i) = (T i).q (x i) ∧ (T i).c (y i) = (T i).c (x i)

def TiltExchange : Prop :=
  ∀ {G : Type} [AddCommGroup G] (M : Menu G) (p : Triple) (b : ℤ), M.Exchange →
    0 ≤ b → (recost M p b).Exchange

def TiltSeparates : Prop :=
  ∀ {n s : ℕ} {G : Type} [AddCommGroup G] (A : Fin s → Path n)
    (T : Fin s → Menu G) (d : Fin n → ℤ) (x z : Pick T) (u q : Quote n s),
    Quoted A T d x u → Quoted A (tilted T x) d z q →
    Separated A (tilted T x) d z ∧
    (∀ a yes y, answer A (tilted T x) d a yes y → answer A T d a yes y)

end GroupOptimization.GeneralDeltaIP.Flow.Tables
