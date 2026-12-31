import GeneralDeltaChallenges.PrunePattern

/-! # A grid and a cone on the same grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

open Grid

abbrev Cone (n : ℕ) := Edge n ⊕ Vertex n

def rays (n : ℕ) : Bits (Vertex n) →ₗ[ZMod 2] Bits (Cone n) where
  toFun z := Sum.elim (difference n z) z
  map_add' x y := by funext i; cases i <;> simp
  map_smul' a x := by funext i; cases i <;> simp

def cone (n : ℕ) := LinearMap.range (rays n)

def ThreeGrids : Prop := ∀ m, ∃ n, HasMinor (gradient n) (triples (gradient m))

def ThreeCones : Prop := ∀ m, ∃ n, HasMinor (cone n) (triples (cone m))

def Sample : Prop :=
  ∀ (B : Type) [Fintype B] (m : ℕ), ∃ n : ℕ, ∀ z : Vertex n → B,
    ∃ (r s : Fin (m+1) ↪o Fin (n+1)) (b : B), ∀ i j, z (r i,s j) = b

structure Axis (r : Fin (m+1) ↪o Fin (n+1)) (a : Fin m → Fin n)
    (p : Fin (n+1) → Fin (m+1)) : Prop where
  inj : Injective a
  back : ∀ i, p (r i) = i
  left : ∀ i, p (a i).castSucc = i.castSucc
  right : ∀ i, p (a i).succ = i.succ
  flat : ∀ i ∉ Set.range a, p i.castSucc = p i.succ
  force : ∀ u : Bits (Fin (n+1)), (∀ i ∉ Set.range a, u i.castSucc = u i.succ) →
    ∀ i, u (a i).castSucc = u (r i.castSucc) ∧ u (a i).succ = u (r i.succ)

def MakeAxis : Prop :=
  ∀ {n m : ℕ} (r : Fin (m+1) ↪o Fin (n+1)), ∃ a p, Axis r a p

def lines (r s : Fin (m+1) ↪o Fin (n+1)) : Set (Edge n) :=
  {e | Sum.elim (fun i ↦ i.2 ∈ Set.range s) (fun j ↦ j.1 ∈ Set.range r) e}

def panel (r s : Fin (m+1) ↪o Fin (n+1)) : Set (Cone n) :=
  {e | Sum.elim (fun i ↦ i ∈ lines r s)
    (fun j ↦ j.1 ∈ Set.range r ∧ j.2 ∈ Set.range s) e}

def ReadLines : Prop :=
  ∀ {n m : ℕ} (r s : Fin (m+1) ↪o Fin (n+1)),
    HasMinor (project (gradient n) (lines r s)) (gradient m) ∧
    HasMinor (project (cone n) (panel r s)) (cone m)

def ColourLines : Prop :=
  ∀ m, ∃ n, ∀ z : Bits (Cone n), ∃ (r s : Fin (m+1) ↪o Fin (n+1)) (u : Bits (Vertex n)),
    Set.EqOn (rays n u) z (panel r s)

def ThinGrids : Prop := ∀ m, ∃ n, Thin (gradient n) (gradient m)

def ThinCones : Prop := ∀ m, ∃ n, Thin (cone n) (cone m)

def RegularGrid : Prop := Retain Edge gradient

def RegularCone : Prop := Retain Cone cone

end GroupOptimization.GeneralDeltaIP.Prune
