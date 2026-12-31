import GeneralDeltaChallenges.Grid
import GeneralDeltaChallenges.CliqueSpanning

/-! # Stars in any graph realization of the grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d b : ℕ}
    {v w : Vertex n} {a z : Edge n → V} {i j : Fin n} {e : Edge n}

def left : Edge n → Vertex n := Sum.elim
  (fun e ↦ (e.1.castSucc,e.2)) (fun e ↦ (e.1,e.2.castSucc))

def right : Edge n → Vertex n := Sum.elim
  (fun e ↦ (e.1.succ,e.2)) (fun e ↦ (e.1,e.2.succ))

def hits (v : Vertex n) (e : Edge n) := left e = v ∨ right e = v

def near (i : Fin n) (v : Fin (n+1)) := v = i.castSucc ∨ v = i.succ

def deep (v : Vertex n) :=
  2 ≤ v.1.val ∧ v.1.val + 2 ≤ n ∧ 2 ≤ v.2.val ∧ v.2.val + 2 ≤ n

def StarSmall : Prop :=
  ∀ {n : ℕ} (v : Vertex n), deep v →
    ∀ x ∈ gradient n, (∀ e, ¬ hits v e → x e = 0) →
    ∀ e e', hits v e → hits v e' → x e = x e'

def NoSplit : Prop :=
  ∀ {n : ℕ} (v : Vertex n) (S : Set (Edge n)), deep v →
    (∀ i j, Mixed S i j → near i v.1 ∧ near j v.2) →
    ∀ e e', ¬ hits v e → ¬ hits v e' → (e ∈ S ↔ e' ∈ S)

def color (a : Edge n → V) (u : Bits V) := {e | u (a e) = 1}

def Uniform : Prop :=
  ∀ {n : ℕ} {V : Type} (a z : Edge n → V), LinearMap.range (Clique.cuts a z) = gradient n →
    ∀ (v : Vertex n) (u : Bits V), (∀ e, ¬ hits v e → u (a e) = u (z e)) →
    ∀ i j, Mixed (color a u) i j → near i v.1 ∧ near j v.2

def RealStar : Prop :=
  ∀ {n : ℕ} {V : Type} (a z : Edge n → V), LinearMap.range (Clique.cuts a z) = gradient n →
    ∀ v : Vertex n, deep v → ∃ t : V, ∀ e, hits v e ↔ a e = t ∨ z e = t

end GroupOptimization.GeneralDeltaIP.Interior
