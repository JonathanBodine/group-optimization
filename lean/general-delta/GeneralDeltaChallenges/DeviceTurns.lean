import GeneralDeltaChallenges.DeviceStar

/-! # Simultaneous replacement on disjoint triples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}

def Apart (r : C → Fin 3 → E) (J : Finset C) :=
  (∀ i ∈ J, Injective (r i)) ∧
    ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Set.range (r i)) (Set.range (r j))

def Free (W : Space E) (r : C → Fin 3 → E) (J : Finset C) :=
  ∀ i ∈ J, shift (r i) ∈ W

def Even (W : Space E) (r : C → Fin 3 → E) (J : Finset C) :=
  ∀ i ∈ J, ∀ x ∈ W, parity (r i) x = 0

def turn (r : C → Fin 3 → E) (J : Finset C) : Bits E →ₗ[ZMod 2] Bits E where
  toFun x := x + ∑ i ∈ J, parity (r i) x • shift (r i)
  map_add' x y := by
    have eq (i) : parity (r i) (x+y) = parity (r i) x + parity (r i) y := by
      simp only [parity,Pi.add_apply]
      ac_rfl
    simp only [eq,add_smul,Finset.sum_add_distrib]
    ac_rfl
  map_smul' a x := by
    have eq (i) : parity (r i) (a • x) = a * parity (r i) x := by simp [parity,mul_add]
    simp only [eq,RingHom.id_apply,smul_add,Finset.smul_sum,smul_smul]

def CorrectParity : Prop :=
  ∀ {E C : Type} [Fintype E] (V : Space E) (r : C → Fin 3 → E) (J : Finset C),
    Even V r J → ∃ R : Space E, Regular R ∧ Even R r J ∧
      distance V R ≤ 4 * regularDistance V

def TurnFlags : Prop :=
  ∀ {E C : Type} [Fintype E] (W : Space E) (r : C → Fin 3 → E) (J : Finset C),
    Apart r J → Free W r J → nonregularity (W.map (turn r J)) ≤ nonregularity W

def TurnDistance : Prop :=
  ∀ {E C : Type} [Fintype E] (W : Space E) (r : C → Fin 3 → E) (J : Finset C),
    Apart r J → Free W r J → regularDistance W ≤ 4 * regularDistance (W.map (turn r J))

end GroupOptimization.GeneralDeltaIP.Device
