import GeneralDeltaChallenges.RailReadWeights

/-! # Assembling the two independent tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Pool (p : ℕ) := Bundle p Bool ⊕ Bundle p Unit

def pool {P : J → Bits (Rim n)} (q : Pattern P h (p*4)) (rev : Bool) : Pool p → J :=
  Sum.elim (grouped q.first.row) (grouped (single (sampleRow q rev)))

def PoolInj : Prop :=
  ∀ {J : Type} {n h p : ℕ} {P : J → Bits (Rim n)} (q : Pattern P h (p*4)) (rev : Bool),
    Injective (pool q rev)

def leftHalf (x : Bits (Pool p)) := x ∘ Sum.inl
def rightHalf (x : Bits (Pool p)) := x ∘ Sum.inr

structure Split (Q : Pool p → Bits (Rim n)) (v : Fin (p*4) → Fin 3 → Rim n)
    (w : Fin (p*4) → Arm → Rim n) (U : Bool → Bits (Fin 3)) (D L : Unit → Bits Arm) : Prop where
  first : ∀ x i a, SquareTest.transpose Q x (group v i a) =
    weight Laminar.triple U (leftHalf x) i a
  second : ∀ x i a, SquareTest.transpose Q x (group w i a) =
    weight D L (rightHalf x) i a

def Separate : Prop :=
  ∀ {J : Type} {n h p : ℕ} {P Q : J → Bits (Rim n)} (q : Pattern P h (p*4))
    (rev : Bool), Centered q rev Q → Split (Q ∘ pool q rev) q.first.col (sampleCol q rev)
      (firstTail q) (fun _ ↦ q.diag - eraser q rev) (fun _ ↦ q.low - q.high)

def unused (u : Upper k) (s : Lower l) : Set (Pool p) :=
  {i | Sum.elim (fun b ↦ b.2 ∉ u.support) (fun b ↦ b.2 ∉ s.support) i}

def tiesAt (v : Fin (p*4) → Fin 3 → Rim n) (w : Fin (p*4) → Arm → Rim n)
    (u : Upper k) (s : Lower l) :=
  Sum.elim (links v u) (links w s)

def Constraint : Prop :=
  ∀ {p n k l : ℕ} {Q : Pool p → Bits (Rim n)} {v : Fin (p*4) → Fin 3 → Rim n}
    {w : Fin (p*4) → Arm → Rim n} {U : Bool → Bits (Fin 3)} {D L : Unit → Bits Arm},
    Split Q v w U D L → ∀ (u : Upper k) (s : Lower l) x,
    valid Q (tiesAt v w u s) (unused u s) x ↔
      groupFit Laminar.triple U u (leftHalf x) ∧ groupFit D L s (rightHalf x)

def outlets (v : Fin (p*4) → Fin 3 → Rim n) (w : Fin (p*4) → Arm → Rim n)
    (u : Upper k) (s : Lower l) (e : Equiv.Perm (Fin 3)) (b : Bool) :=
  paired (route v (u.target ∘ e)) (route w (s.target ∘ orient b))

def Combine : Prop :=
  ∀ {p n k l : ℕ} {Q : Pool p → Bits (Rim n)} {v : Fin (p*4) → Fin 3 → Rim n}
    {w : Fin (p*4) → Arm → Rim n} {U : Bool → Bits (Fin 3)} {D L : Unit → Bits Arm}
    {u : Upper k} {s : Lower l},
    Split Q v w U D L → Solves Laminar.triple U u colors → Solves D L s stripe →
    ∀ (e : Equiv.Perm (Fin 3)) (b : Bool), ∃ unit enc,
      Decoder Q (outlets v w u s e b) (tiesAt v w u s) (unused u s) unit enc e

def Bound : Prop :=
  ∀ {J : Type} [Fintype J] {p n k : ℕ} {P : J → Bits (Rim n)},
    0 < p → Pattern P (p*3+1) (p*4) → limited (attached P) k → p ≤ k + 6

end GroupOptimization.GeneralDeltaIP.RailRead
