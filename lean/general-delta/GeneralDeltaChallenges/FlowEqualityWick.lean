import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Alternating pairing sums and boundary tests for a skew form -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

variable {K V A : Type} [Field K]

/-- Signed deletion of one position, with the given weight. -/
def contract (f : V → K) (F : List V → K) : List V → K
  | [] => 0
  | x :: L => f x * F L - contract f (fun M ↦ F (x :: M)) L

/-- Expand at most n pairs, using the first remaining position at each step. -/
def expand (B : V → V → K) : ℕ → List V → K
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _+1, [] => 1
  | n+1, x :: L => contract (B x) (expand B n) L

def pf (B : V → V → K) (L : List V) := expand B L.length L

def Skew (B : V → V → K) := ∀ x y, B x y = -B y x

def Orthogonal (B : V → V → K) (L M : List V) :=
  ∀ x ∈ L, ∀ y ∈ M, B x y = 0

def WickProduct : Prop :=
  ∀ {K V : Type} [Field K] (B : V → V → K) (L M : List V),
    Orthogonal B L M → pf B (L ++ M) = pf B L * pf B M

def WickSchur : Prop :=
  ∀ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K), Skew (fun x y ↦ B x y) →
    ∀ (L : List V) (M : List (V × V)),
      (∀ p ∈ M, p.1 - p.2 ∈ Submodule.span K {x | x ∈ L}) →
      Orthogonal (fun x y ↦ B x y) (M.map Prod.snd) L →
      pf (fun x y ↦ B x y) (M.map Prod.fst ++ L) =
        pf (fun x y ↦ B x y) (M.map Prod.snd) * pf (fun x y ↦ B x y) L

end GroupOptimization.GeneralDeltaIP.Flow.Wick
