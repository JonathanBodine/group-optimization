import GeneralDeltaChallenges.RepairPotential

/-! # A pair join from vertex or gap repairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def boundaryMap (E : Type) (d : Bits M →ₗ[ZMod 2] Bits J) :
    Bits (E ⊕ M) →ₗ[ZMod 2] Bits (E ⊕ J) :=
  LinearMap.pi (Sum.elim (fun i ↦ LinearMap.proj (.inl i))
    (fun j ↦ (LinearMap.proj j).comp (d.comp (marks E M))))

def gaps (T : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits J) :=
  T.map (boundaryMap E d)

def constantsOnly (d : Bits M →ₗ[ZMod 2] Bits J) :=
  ∀ x, d x = 0 → ∃ c : ZMod 2, ∀ i, x i = c

def VertexJoin : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (a b : E → I) (p : M → I) (S : Set E) (R : Relations.Rel E M) (k : ℕ),
    Pair.Supported (domain R) Sᶜ → repair (coeff R Sᶜ) k →
    ∃ W, Pair.Join W S ∧ distance (dual (matching (edgeSide a b p S) R)) W ≤ k

def GapJoin : Prop :=
  ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J]
    (T R : Relations.Rel E M) (S : Set E) (d : Bits M →ₗ[ZMod 2] Bits J) (k : ℕ),
    Pair.Supported (domain T) S → Pair.Supported (domain R) Sᶜ → translation T →
    constantsOnly d → EvenMarks (gaps T d) → PairGen (gaps T d) → repair (gaps R d) k →
    ∃ W, Pair.Join W S ∧ distance (matching T R) W ≤ k

def VertexTable : Prop :=
  ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    (a b : E → I) (p : M → I) (S : Set E) (R : Relations.Rel E M) (k : ℕ),
    Pair.Supported (domain R) Sᶜ → translation R → freeInput R →
    tableCost (coeff R Sᶜ) k →
    ∃ W, Pair.Join W S ∧ distance (dual (matching (edgeSide a b p S) R)) W ≤ repairCost (3*k)

end GroupOptimization.GeneralDeltaIP.PairRepair
