import GeneralDeltaChallenges.RailPlanGaps

/-! # Equal lower differences and the choice of a track -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

structure Setting (T : Arm → Arm → Prop) (a : Fin 3) (k : ℕ) where
  small : k ≤ 2
  pins : Fin k → Fin 3
  other : ∀ i, ¬axis T (pins i) a
  split : ∀ i j, i ≠ j → ¬axis T (pins i) (pins j)
  gap : Fin 3 → Spot (Fin 3)
  distinct : Injective gap
  early : ∀ i, (gap i).1.val ≤ k
  same : ∀ i, axis T (gap i).2 a

def SettingExists : Prop :=
  ∀ (T : Arm → Arm → Prop), Equivalence T → ∃ a k, Nonempty (Setting T a k)

def selects (D L : Bits Arm) (k : ℕ) (f : Fin k → Fin 3) (u v : Fin k → Bool) :=
  ∀ i, D (f i,u i) = 1 ∧ D (f i,v i) = 1 + L (f i,u i)

def chain (k : ℕ) (bound : k ≤ 2) (f : Fin k → Fin 3) (u v : Fin k → Bool)
    (target : Fin 3 → Spot Arm) : Lower k where
  keep := fun _ ↦ (0,())
  support := {i | i.1.val ≤ k}
  start := fun i ↦ (⟨i.val,by omega⟩,f i,u i)
  stop := fun i ↦ (⟨i.val+1,by omega⟩,f i,v i)
  target := target
  encode := fun z i ↦ if i.1.val ≤ k then z () else 0

def word (D L : Bits Arm) (k : ℕ) :=
  signal (fun _ : Unit ↦ D) (fun _ ↦ L)
    (fun i ↦ if i.1.val ≤ k then 1 else 0)

def Ties : Prop :=
  ∀ {k : ℕ} (bound : k ≤ 2) (D L : Bits Arm), (∀ a, derivativeAt L a = 0) →
    ∀ (f : Fin k → Fin 3) (u v : Fin k → Bool) (target : Fin 3 → Spot Arm),
    selects D L k f u v → (∀ i, word D L k (target i) = bits i) →
      Solves (fun _ ↦ D) (fun _ ↦ L) (chain k bound f u v target) stripe

def Target : Prop :=
  ∀ {n k : ℕ} {T : Arm → Arm → Prop} {a : Fin 3} (_q : Setting T a k) (D L : Bits Arm)
    (g : Fin 4 → Fin 3 → Gap n), Positions g D L →
    (∀ b, derivativeAt D b ≠ 0) → (∀ b, derivativeAt L b = 0) →
    ∃ t : Fin 3 → Spot Arm, StrictMono (see g ∘ t) ∧ (∀ i, axis T (t i).2.1 a) ∧
      ∀ i, word D L k (t i) = bits i

def Equal : Prop :=
  ∀ {n k : ℕ} {T : Arm → Arm → Prop} {a : Fin 3}, Equivalence T →
    (∀ b x, T (b,x) (b,false)) → Setting T a k →
    ∀ (D L : Bits Arm) (g : Fin 4 → Fin 3 → Gap n), Positions g D L →
    (∀ b, derivativeAt D b ≠ 0) → (∀ b, derivativeAt L b = 0) → lowerPlan T a D L g k

def Bottom : Prop :=
  ∀ (T : Arm → Arm → Prop) (D H L : Bits Arm), Equivalence T →
    (∀ b x, T (b,x) (b,false)) → (∀ b, derivativeAt D b ≠ derivativeAt H b) →
    ∃ a k, ∀ (rev : Bool) {n : ℕ} (g : Fin 4 → Fin 3 → Gap n),
      let d := D - (if rev then L else H)
      Positions g d (L - H) → lowerPlan T a d (L - H) g k

end GroupOptimization.GeneralDeltaIP.RailPlan
