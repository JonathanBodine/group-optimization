import GeneralDeltaChallenges.ForestLimits

/-! # Labelled tables for the three normalized views -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ}

structure Table (N m : ℕ) where
  u : Fin N → Fin m
  v : Fin N → Fin m
  R : Fin N → View → Prop
  r : View → Fin m → ℚ
  x : Fin N → View → ℚ
  y : Fin N → View → ℚ

structure Given {Ω : Type} (E : Env Ω) {N m : Ω → ℕ}
    (D : ∀ i, Table (N i) (m i)) : Prop where
  u : SP E (fun i ↦ Path.labels (D i).u)
  v : SP E (fun i ↦ Path.labels (D i).v)
  dom : ∀ j, SP E (fun i ↦ .mask {e | (D i).R e j})
  r : ∀ j, SP E (fun i ↦ .rats ((D i).r j))
  x : ∀ j, SP E (fun i ↦ .rats (fun e ↦ (D i).x e j))
  y : ∀ j, SP E (fun i ↦ .rats (fun e ↦ (D i).y e j))

def Table.cuts (D : Table N m) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :
    Finset (Fin m) :=
  {t | ∃ e ∈ P, slice T D.r (D.R e) (D.u e) (D.v e) (D.x e) (D.y e) t}

def roots (T : ForestLift.Tree (Fin m)) : Finset (Fin m) := {v | v ∉ live T}

def Table.terminals (D : Table N m) (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :=
  D.cuts T P ∪ step ∅ (roots T)

def CutCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {P : ∀ i, Set (Fin (N i))}, Known E T → Given E D →
    SP E (fun i ↦ .mask (P i).toFinset) →
    SP E (fun i ↦ .mask ((D i).cuts (T i) (P i)))

def TerminalCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {D : ∀ i, Table (N i) (m i)}
    {P : ∀ i, Set (Fin (N i))}, Known E T → Given E D →
    SP E (fun i ↦ .mask (P i).toFinset) →
    SP E (fun i ↦ .mask ((D i).terminals (T i) (P i)))

end GroupOptimization.GeneralDeltaIP.ForestCode
