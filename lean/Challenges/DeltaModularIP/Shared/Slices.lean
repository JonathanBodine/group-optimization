module

public import Challenges.DeltaModularIP.Shared.Preliminaries
public import Challenges.GroupConstrainedIP.TreeMarkers

/-!
# Bounded boxes and the slices of Corollary 1.4
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

/-! ## The slices of Corollary 1.4 -/

/-- Corollary 1.4 and Section 18.5. The finite box, working profit and optional
stored direction accompany a single product R and matrix F. Each slice has its
own translate v and level t. The order of coordinates is that of the input. -/
structure Slices (n : ℕ) where
  ℓ : Fin n → ℤ
  u : Fin n → ℤ
  p : Fin n → ℤ
  direction : Option (Fin n → ℤ)
  blocks : EdgeSum n
  k : ℕ
  F : Matrix (Fin k) (Fin n) ℤ
  count : ℕ
  v : Fin count → IP.Fractions n
  t : Fin count → Fin k → ℤ

namespace Slices

variable (S : Slices n) (B : Box n) (L R : RationalSpace (Fin n))

/-- Corollary 1.4. List the finite endpoints, working profit, zero or one
directions, the factors of R, F and the pairs (v,t) in slice order. As in
Theorem 18.2, mark the present terminal signs before reading them. -/
def output : Value :=
  .pair (.pair (.integerVector S.ℓ) (.integerVector S.u))
    (.pair (.pair (.integerVector S.p) (.ofList .integerVector S.direction.toList))
      (.pair S.blocks.markedOutput (.pair (.integerMatrix S.F)
        (.vec S.count fun i ↦ .pair (.fractions (S.v i)) (.integerVector (S.t i))))))

/-- Corollary 1.4. At every call form the indexed query, attach the labels and the
prepared output, and pair the result with the fixed units of `start`. -/
def argumentCost (i : Fin S.count) (query : Value) : Cost :=
  let index := Value.idx i.val
  let tagged := Value.pair index query
  let labelled := Value.pair B.labels.input tagged
  let data := Value.pair S.output labelled
  let units := Value.pair (.idx 1) (.rat 1)
  ((Cost.formPair index query).join (.formPair B.labels.input tagged)).join
    ((Cost.formPair S.output labelled).join (.formPair units data))

/-- Corollary 1.4, as in Lemma 2.8. Narrow to a finite subbox preserving
feasibility. Either keep the profit and recover every optimum directly, or
use zero profit and save a direction that works at every remaining feasible point. -/
def Narrows (W : ℕ) : Prop :=
  B.Narrowing L W S.ℓ S.u (S.direction = none ∧ S.p = B.profit)
    (fun w ↦ S.direction = some w ∧ S.p = 0)

end Slices

end GroupOptimization.DeltaModularIP.StableBox
