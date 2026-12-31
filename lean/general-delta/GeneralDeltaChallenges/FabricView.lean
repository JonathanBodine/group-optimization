import GeneralDeltaChallenges.FabricGraph
import GeneralDeltaChallenges.ShoreBoth

/-! # The local functionals read by a central graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Matrix Module Function
open Binary Replication DisplayTree
open GroupConstrainedIP Assembly StarRefinement Packing
open PortChart (Bin Triple)
open scoped Classical

variable {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b} {j : Fin k}

def observed (S : SignedTree n b k) (p : Bool) (u : Fin b)
    (f : Words S → Bin) : Prop :=
  (∀ x ∈ joined S p, f x = 0) ∨
  (∃ a, ∀ x ∈ joined S p, f x = atNode S u x a) ∨
  ∃ j i, ∀ x ∈ joined S p, f x = port S p u j x i

def captures (L : Rational n) (S : SignedTree n b k) (p : Bool)
    (u : Fin b) (h : S.Placement) (P : Shore.Family n) :=
  ∀ i (f : (Shore.Domain P i → Bin) →ₗ[Bin] Bin),
    (∀ z ∈ Saturation.modTwo (segment L (P i) true), f z = 0) →
    observed S p u (fun x ↦ f (x ∘ location h ∘ Shore.label P i))

def Capture : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b}
    {L : Rational n} {p : Bool} {W : Space n} (v : S.Valid), Owns S home → shows S p W →
    DisplayTree.ready L W S home u → captures L S p u v.toPlacement (Shore.district S home u)

def Graphic : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} {u : Fin b} {L : Rational n}
    {p : Bool} {W : Space n} {P : Shore.Family n} {h : S.Placement},
    shows S p W → captures L S p u h P → visible S p u → Shore.graphic L W P

def LowCost : Prop :=
  ∀ {n b k : ℕ} {S : SignedTree n b k} {u : Fin b} {L : Rational n}
    {W : Space n} {P : Shore.Family n} {h : S.Placement},
    shows S false W → captures L S false u h P → low S u →
      ∃ R, distance W R ≤ 5 ∧ Shore.graphic L R P

def Cover : Prop :=
  ∀ {n b k r : ℕ} {S : SignedTree n b k} {home : Fin n → Fin b} {u : Fin b}
    {L : Rational n} {A : Matrix (Fin r) (Fin n) ℤ}, Model A S → Owns S home →
    DisplayTree.ready L (Binary.rowSpace A) S home u →
      Shore.twoSided L (Shore.district S home u)
        (distance (Saturation.modTwo L) (Binary.rowSpace A) + 5)

end GroupOptimization.GeneralDeltaIP.Fabric
