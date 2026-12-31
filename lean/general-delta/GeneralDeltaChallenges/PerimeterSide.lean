import GeneralDeltaChallenges.PerimeterCanvas

/-! # Coordinates relative to one side of a wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

structure Side where
  vertical : Bool
  upper : Bool

instance finiteSide : Fintype Side :=
  Fintype.ofEquiv (Bool × Bool)
    ⟨fun p ↦ ⟨p.1,p.2⟩, fun e ↦ (e.vertical,e.upper), fun _ ↦ rfl, fun _ ↦ rfl⟩

def size (r : ℕ) (e : Side) := if e.vertical then 2*r else r
def length (r : ℕ) (e : Side) := if e.vertical then r else 2*r

def insideOf (n : ℕ) (b : Bool) (x : ℕ) := if b then n+1 - x else x

def depth (e : Side) (P : Site r) :=
  insideOf (size r e) e.upper (if e.vertical then col P else row P)

def along (e : Side) (P : Site r) := if e.vertical then row P else col P

def direction (r : ℕ) (e : Side) (y : ℕ) :=
  decide (((if e.upper then 2*r else 1) + y) % 2 = 1)

def RectTied : Prop :=
  ∀ (r l u b c : ℕ), 1 ≤ l → l+3 ≤ u → u ≤ 2*r → 1 ≤ b → b ≤ c → c ≤ r →
    Tied (lo r) (hi r) (box col row l u b c)

def SideBox : Prop :=
  ∀ (r A : ℕ) (e : Side), 4 ≤ A → A+10 ≤ r →
    ∀ l u b c, 1 ≤ l → l+3 ≤ u → u ≤ A+4 → 1 ≤ b → b+3 ≤ c → c ≤ length r e →
    Tied (lo r) (hi r) (box (depth e) (along e) l u b c)

def SideAttach : Prop :=
  ∀ (r A : ℕ) (e : Side), 4 ≤ A → A+10 ≤ r →
    ∀ y, 12 ≤ y → y+12 ≤ length r e →
      CanAttach (lo r) (hi r) (depth e) (along e) A y (direction r e y)

def WallCanvas : Prop :=
  ∀ (r A : ℕ) (e : Side), 4 ≤ A → A+10 ≤ r →
    Canvas (lo r) (hi r) (depth e) (along e) A (length r e) (direction r e)

end GroupOptimization.GeneralDeltaIP.Perimeter
