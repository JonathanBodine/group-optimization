import GeneralDeltaChallenges.AstraBoundary

/-! # Claim 10.A. Projecting away ports absorbed by a center. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Center

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Boundary

variable {J C Z : Type} [AddCommGroup Z] [Module (ZMod 2) Z]
  {P X Q : J → Type}

/-- The center is parametrized linearly by z in H. The physical coordinates
are edge z, and port j reads trace j z. This includes projection from the
center subspace itself and incidence maps of arbitrary graphs. -/
structure Star (Z C : Type) [AddCommGroup Z] [Module (ZMod 2) Z]
    (X P : J → Type) where
  H : Submodule (ZMod 2) Z
  edge : Z →ₗ[ZMod 2] Bits C
  trace : ∀ j, Z →ₗ[ZMod 2] Bits (P j)
  U : ∀ j, Space (X j ⊕ P j)
  side : ∀ j, Boundary.side (U j) (H.map (trace j))

namespace Star

variable (S : Star Z C X P) (f : ∀ j, Q j → P j)

def takePort (j : J) := Replication.read (ZMod 2) (f j)

def allowed (j : J) := (S.H.map (S.trace j)).map (takePort f j)

def joint (c : Bits C) (x : ∀ j, Bits (X j)) :=
  ∃ z ∈ S.H, S.edge z = c ∧ ∀ j, Sum.elim (x j) (S.trace j z) ∈ S.U j

def wing (j : J) (x : Bits (X j)) (q : Bits (Q j)) :=
  ∃ p, Sum.elim x p ∈ S.U j ∧ takePort f j p = q

def projected (c : Bits C) (x : ∀ j, Bits (X j)) :=
  ∃ z ∈ S.H, S.edge z = c ∧ ∀ j, S.wing f j (x j) (takePort f j (S.trace j z))

/-- On the common image the kernel of the retained coordinates is exactly
the set of readings supplied by a center vector supported on this port. -/
def absorbs :=
  ∀ j z, z ∈ S.H → (takePort f j (S.trace j z) = 0 ↔
    ∃ w ∈ S.H, S.edge w = 0 ∧ S.trace j w = S.trace j z ∧ ∀ i, i ≠ j → S.trace i w = 0)

def identities : Prop :=
  (∀ c x, S.joint c x ↔ S.projected f c x) ∧
  (∀ j q, (q ∈ S.allowed f j ↔ ∃ z ∈ S.H, takePort f j (S.trace j z) = q) ∧
    (q ∈ S.allowed f j ↔ ∃ x, S.wing f j x q)) ∧
  (∀ j x p q, S.wing f j x p → S.wing f j x q → p = q) ∧
  (∀ j u, ((∃ c x, S.joint c x ∧ x j = u) ↔ ∃ p, S.wing f j u p) ∧
    ((∃ x, S.joint 0 x ∧ x j = u ∧ ∀ i, i ≠ j → x i = 0) ↔ S.wing f j u 0)) ∧
  ∀ z ∈ S.H, ∃ x : ∀ i, Bits (X i), ∀ j, S.wing f j (x j) (takePort f j (S.trace j z))

end Star

def Absorb : Prop :=
  ∀ {J C Z : Type} [Fintype J] [AddCommGroup Z] [Module (ZMod 2) Z] {P X Q : J → Type}
    (S : Star Z C X P) (f : ∀ j, Q j → P j), S.absorbs f → S.identities f

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Center
