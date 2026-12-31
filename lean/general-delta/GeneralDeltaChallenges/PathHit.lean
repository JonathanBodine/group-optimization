import GeneralDeltaChallenges.PathShift

/-! # Hitting a family of paths with four tree edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathHit

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n m : ℕ} {Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {C : Fin r → Finset (Fin m)} {a c : Fin n → Fin m} {J : Finset (Fin n)}

def nested (C : Fin r → Finset (Fin m)) :=
  ∀ i j, C i ⊆ C j ∨ C j ⊆ C i ∨ Disjoint (C i) (C j)

def crosses (X : Finset (Fin m)) (a c : Fin m) :=
  (a ∈ X ∧ c ∉ X) ∨ (a ∉ X ∧ c ∈ X)

def draws (Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (C : Fin r → Finset (Fin m)) (a c : Fin n → Fin m) :=
  ∀ i j, Y i j ≠ 0 ↔ crosses (C i) (a j) (c j)

def cuts (T : TreeEdges r) (i : Fin r) : Finset (Fin (r+1)) :=
  {v | ¬ T.joined {k | k ≠ i} 0 v}

def Laminar : Prop :=
  ∀ {r n : ℕ} (T : TreeEdges r) (P : ColumnPairs r n), T.Tree →
    nested (cuts T) ∧ draws ((pathMatrix T P).map (Int.castRingHom (ZMod 2)))
      (cuts T) P.tail P.head

def shared (C : Fin r → Finset (Fin m)) (u v : Fin m) : Finset (Fin r) :=
  {i | u ∈ C i ∧ v ∈ C i}

def touch (Y : Matrix (Fin r) (Fin n) (ZMod 2)) (j k : Fin n) :=
  ∃ i, Y i j ≠ 0 ∧ Y i k ≠ 0

def hits (Y : Matrix (Fin r) (Fin n) (ZMod 2)) (B : Finset (Fin r)) (j : Fin n) :=
  ∃ i ∈ B, Y i j ≠ 0

def Deepest : Prop :=
  ∀ {r n m : ℕ} (Y : Matrix (Fin r) (Fin n) (ZMod 2))
    (C : Fin r → Finset (Fin m)) (a c : Fin n → Fin m),
    nested C → draws Y C a c → ∀ J : Finset (Fin n), J.Nonempty →
    ∃ j ∈ J, ∃ B : Finset (Fin r), B.card ≤ 2 ∧ ∀ k ∈ J, touch Y j k → hits Y B k

def triple (Y : Matrix (Fin r) (Fin n) (ZMod 2)) (J : Finset (Fin n)) :=
  ∃ f : Fin 3 → Fin n, (∀ i, f i ∈ J) ∧ ∀ i j, i ≠ j → ¬ touch Y (f i) (f j)

def Four : Prop :=
  ∀ {r n : ℕ} (Y : Matrix (Fin r) (Fin n) (ZMod 2)), IsPath Y →
    ∀ J : Finset (Fin n), triple Y J ∨
      ∃ B : Finset (Fin r), B.card ≤ 4 ∧ ∀ j ∈ J, hits Y B j

end GroupOptimization.GeneralDeltaIP.PathHit
