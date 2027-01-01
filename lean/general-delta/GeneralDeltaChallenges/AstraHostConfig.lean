import GeneralDeltaChallenges.AstraHostJoin
import GeneralDeltaChallenges.AstraHostCoordinate

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # Configurations for a signed block

A block lists signed unit columns at distinct vertices. Its private
rows can be dependent. Sites of a configuration are the nonempty fibers
of owner. The private matrix records all of their rows together, with
each row stored in the fiber of its unit pivot. Assigned directions are
encoded by signed representatives, padded by zeros to length three.
The relation uses sum-zero terminal vectors. -/

variable {n d m v : ℕ}

def RepresentsDir {I : Type} (A : Matrix (Fin d) I ℤ) (x : Fin d → ℤ) :=
  x = 0 ∨ ∃ j, Dir x (A.col j)

def Shape (T : Matrix (Fin d) (Fin 3) ℤ) :=
  (T.col 1 = 0 ∧ T.col 2 = 0) ∨
    (T.col 0 ≠ 0 ∧ T.col 1 ≠ 0 ∧ ¬ Dir (T.col 0) (T.col 1) ∧
      ∃ s : ℤ, IsUnit s ∧ T.col 2 = T.col 0 + s • T.col 1)

def Signed {I J : Type} (D : Matrix I J ℤ) [DecidableEq I] :=
  ∃ a : J → I, Function.Injective a ∧ ∀ j, ∃ s : ℤ, IsUnit s ∧ D.col j = Pi.single (a j) s

structure Block (v m : ℕ) where
  n : ℕ
  p : ℕ
  M : Matrix (Fin p) (Fin n) ℤ
  P : Matrix (Fin v) (Fin n) ℤ
  D : Matrix (Fin v) (Fin m) ℤ
  tu : M.IsTotallyUnimodular
  signs : Signed D
  exports : ∀ z, Circuits.Circuit (Circuits.null M) z →
    P *ᵥ z = 0 ∨ ∃ i j, P *ᵥ z = D.col i - D.col j

def Block.code (B : Block v m) := Value.pair (.idx B.n)
  (.pair (.idx m) (.pair (tab B.M) (.pair (tab B.P) (tab B.D))))

def Block.rel (B : Block v m) (x : Fin B.n → ℚ) (ξ : Fin m → ℚ) :=
  overQ B.M *ᵥ x = 0 ∧ overQ B.P *ᵥ x = overQ B.D *ᵥ ξ

structure Config (m : ℕ) extends Board m where
  e : ℕ
  p : ℕ
  t : ℕ
  M : Matrix (Fin p) (Fin e) ℤ
  P : Matrix (Fin d) (Fin e) ℤ
  I : Fin p → Fin e
  owner : Fin e → Fin t
  T : Fin t → Matrix (Fin d) (Fin 3) ℤ

namespace Config

variable (C : Config m)

def code := Value.pair C.toBoard.code (.pair (tab C.M) (.pair (tab C.P) (.pair (numbers C.I)
  (.pair (numbers C.owner) (.vec C.t fun i ↦ tab (C.T i))))))

structure Valid : Prop where
  tu : C.M.IsTotallyUnimodular
  units : C.M.submatrix id C.I = 1
  clear : C.P.submatrix id C.I = 0
  localRows : ∀ i j, C.owner (C.I i) ≠ C.owner j → C.M i j = 0
  marked : ∀ u i, RepresentsDir C.H ((C.T u).col i)
  shape : ∀ u, Shape (C.T u)
  exports : ∀ z, Circuits.Circuit (Circuits.null C.M) z →
    ∀ j, z j ≠ 0 → RepresentsDir (C.T (C.owner j)) (C.P *ᵥ z)

def rel (x : Fin C.e → ℚ) (ξ : Fin (m+1) → ℚ) :=
  overQ C.M *ᵥ x = 0 ∧ overQ C.P *ᵥ x = overQ C.W *ᵥ ξ

def ternary :=
  (∀ i j, |C.M i j| ≤ 1) ∧ (∀ i j, |C.P i j| ≤ 1) ∧
  (∀ i j, |C.H i j| ≤ 1) ∧ (∀ i j, |C.W i j| ≤ 1) ∧ ∀ u i j, |C.T u i j| ≤ 1

end Config

structure Initial where
  v : ℕ
  m : ℕ
  large : 3 ≤ m
  B : Block v (m+1)

def Initial.src (i : Initial) := Value.pair (.pair (.idx 1) (.rat 1)) i.B.code

def First : Prop :=
  BitRun Initial.src (fun i y ↦ ∃ (C : Config i.m) (h : C.e = i.B.n),
    C.Valid ∧ C.ternary ∧ C.d = (overQ i.B.M).rank + i.m ∧
    C.n ≤ i.B.n + (i.m+1).choose 2 ∧
    (∀ x ξ, ∑ j, ξ j = 0 →
      (C.rel (x ∘ Fin.cast h) ξ ↔ i.B.rel x ξ)) ∧
    (∀ x, overQ i.B.M *ᵥ x = 0 → ∃! ξ, (∑ j, ξ j = 0) ∧ i.B.rel x ξ) ∧
    y = C.code)

end GroupOptimization.GeneralDeltaIP.Astra.Host
