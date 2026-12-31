import GeneralDeltaChallenges.InterpolationCoordinates
import GeneralDeltaChallenges.RepairRoute

/-! # A bounded vertex or gap repair from separate tests on each basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def alternatives (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M)
    (δ : Bits M →ₗ[ZMod 2] Bits M) (k : ℕ) :=
  ∀ D, chart W D → low W (δ.comp H) D k ∨ forest W H D k

def threshold (k : ℕ) := 3 * uniformBound k

def EitherLimit : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (Q : Relations.Rel E M)
    (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (d δ : Bits M →ₗ[ZMod 2] Bits M)
    (k : ℕ), Coordinates Q W H d δ → alternatives W H δ k →
    Limit (dual Q) (output E M) (threshold k) ∨ Limit (gaps Q d) (output E M) (threshold k)

def EitherRepair : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (Q : Relations.Rel E M)
    (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (d δ : Bits M →ₗ[ZMod 2] Bits M)
    (k : ℕ), translation Q → Coordinates Q W H d δ → alternatives W H δ k →
    repair (dual Q) (repairCost (threshold k)) ∨ repair (gaps Q d) (repairCost (threshold k))

def cyclicTest [Fintype E] {n : ℕ} (Q : Relations.Rel E (Fin (n+1))) (k : ℕ) :=
  ∃ (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))), ∃ δ,
    Coordinates Q W H (cyclic n) δ ∧ alternatives W H δ k

def CyclicCoordinates : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (Q : Relations.Rel E (Fin (n+1))),
    translation Q → freeInput Q →
    ∃ (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))), ∃ δ,
      Coordinates Q (domain (dual Q)) H (cyclic n) δ

def CyclicRank : Prop :=
  ∀ {E I : Type} [Fintype E] (a b : E → I) (S : Set E) (n : ℕ)
    (p : Fin (n+1) → I) (Q : Relations.Rel E (Fin (n+1))) (k : ℕ),
    DiskOrder a b S p → cyclicTest Q k → testRank a b p S Q (threshold k)

def CyclicJoin : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E) (n : ℕ)
    (p : Fin (n+1) → I) (Q : Relations.Rel E (Fin (n+1))) (k : ℕ),
    DiskOrder a b S p → Pair.Supported (domain Q) Sᶜ → translation Q → cyclicTest Q k →
    let U := PairRepair.matching (edgeSide a b p S) Q
    ∃ V W, (V = U ∨ V = dual U) ∧ Pair.Join W S ∧ distance V W ≤ repairCost (threshold k)

end GroupOptimization.GeneralDeltaIP.Interpolation
