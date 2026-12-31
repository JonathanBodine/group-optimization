import GeneralDeltaChallenges.PathTwig

/-! # A path test with prescribed differences from several unknown base vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathBundle

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

variable {r n m d : ℕ} {U : Matrix (Fin r) (Fin n) (ZMod 2)}
    {Z : Matrix (Fin r) (Fin m) (ZMod 2)} {c : Fin m → Fin d}
    {v : Fin d → Bits r} {X : Finset (Bits r)}

structure Places (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) (v : Fin d → Bits r) (X : Finset (Bits r)) : Prop where
  shape : Shape univ X
  paths : ∀ j, link X (U.col j)
  base : ∀ i, v i ∈ X
  offset : ∀ j, v (c j) + Z.col j ∈ X

def valid (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) := ∃ v X, Places U Z c v X

def combined (U : Matrix (Fin r) (Fin n) (ZMod 2)) (Z : Matrix (Fin r) (Fin m) (ZMod 2))
    (c : Fin m → Fin d) : Matrix (Fin (r+d)) (Fin (n+(m+m))) (ZMod 2) :=
  (Matrix.of (Fin.append (fun j ↦ grow (U.col j) d) (Fin.append (fun j ↦ grow (Z.col j) d)
    (fun j ↦ grow (Z.col j) d + oneBit ((c j).natAdd r)))))ᵀ

def anchors (r d : ℕ) (T : TreeEdges (r+d)) (i : Fin d) : Bits r :=
  cut (position T (T.tail (i.natAdd r)))

def Witness : Prop :=
  ∀ {r n m d : ℕ} (U : Matrix (Fin r) (Fin n) (ZMod 2))
    (Z : Matrix (Fin r) (Fin m) (ZMod 2)) (c : Fin m → Fin d),
    valid U Z c → IsPath (combined U Z c)

def Decode : Prop :=
  ∀ {r n m d : ℕ} (U : Matrix (Fin r) (Fin n) (ZMod 2))
    (Z : Matrix (Fin r) (Fin m) (ZMod 2)) (c : Fin m → Fin d)
    (T : TreeEdges (r+d)) (P : ColumnPairs (r+d) (n+(m+m))),
    T.Tree → (pathMatrix T P).map (Int.castRingHom (ZMod 2)) = combined U Z c →
    ∃ X, Places U Z c (anchors r d T) X

def Equivalence : Prop :=
  ∀ {r n m d : ℕ} (U : Matrix (Fin r) (Fin n) (ZMod 2))
    (Z : Matrix (Fin r) (Fin m) (ZMod 2)) (c : Fin m → Fin d),
    IsPath (combined U Z c) ↔ valid U Z c

end GroupOptimization.GeneralDeltaIP.PathBundle
