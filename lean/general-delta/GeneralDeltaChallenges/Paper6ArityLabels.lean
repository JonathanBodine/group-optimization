import GeneralDeltaChallenges.Paper6ArityBatch

/-! # The signed assembly and its original dense matrix -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open Gain.Reading Stable.Clause
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Splice

abbrev Flag (t : ℕ) := Option (Literal (Fin t))

variable {s t : ℕ}

/-- A flag is either the ground or a signed site. -/
def site (a : Flag t) := a.map Prod.fst

def sign : Flag t → Fin t → ℤ
  | none => 0
  | some i => Gain.Reading.unit i

def price (x : Fin t → ℚ) (a : Flag t) := x ⬝ᵥ (fun j ↦ (sign a j : ℚ))

def link (a b : Flag t) := sign a - sign b

def lift (f : Fin t → Fin s) (a : Flag t) : Flag s := a.map (Prod.map f id)

def Legal (p : Flag t × Flag t) := site p.1 = site p.2 → p.1 = p.2

variable {I Y : Type} {h m n v : I → ℕ}

/-- A native column is the difference of its signed endpoints. This
includes zero columns (both ground) and units (one ground). -/
def native (D : Y → Flag t × Flag t) : Matrix (Fin t) Y ℚ :=
  Matrix.of fun j y ↦ (link (D y).1 (D y).2 j : ℚ)

structure Panel (Y : Type) (t : ℕ) (h m n : I → ℕ) where
  block : ∀ i, Raw (h i) (m i) (n i)
  labels : ∀ i, Site (m i) → Flag t
  fixed : Y → Flag t × Flag t

abbrev Physical (n : I → ℕ) (Y : Type) := (Σ i, Fin (n i)) ⊕ Y

namespace Panel

variable (A : Panel Y t h m n)

def basis (i : I) : Mat ℚ t (m i) :=
  Matrix.of fun j k ↦ (link (A.labels i k.castSucc) (A.labels i (Fin.last _)) j : ℚ)

def readings (i : I) := A.basis i * rat (A.block i).P

def privatePart : Parts (fun i ↦ Fin (n i)) h t :=
  fun i ↦ ⟨(A.block i).M,0,0,0,0⟩

variable [DecidableEq I]

/-- The matrix on the original physical columns, with the private and
public rows shown separately. The dropped terminal's trace is the
negative sum of the others, so it can be the ground or a signed site. -/
def matrix : Matrix (Fin t ⊕ PortMinor.Rows h) (Physical n Y) ℚ :=
  fromBlocks (Matrix.of fun j e ↦ A.readings e.1 j e.2) (native A.fixed)
    (privateRows A.privatePart) 0

structure Ready : Prop where
  coherent : ∀ i, (A.block i).Ready
  distinct : ∀ i, Injective (site ∘ A.labels i)
  simple : ∀ y, Legal (A.fixed y)
  full : LinearIndependent ℚ A.matrix.row

end Panel

end Splice

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
