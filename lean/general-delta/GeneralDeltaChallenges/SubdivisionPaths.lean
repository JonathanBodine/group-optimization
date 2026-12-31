import GeneralDeltaChallenges.InteriorLift

/-! # Physical paths for the algebraic series classes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Subdivision

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Interior

variable {E V I J : Type} {a z : I → V} {U W : Space E} {X : Space I}
    {n k m r : ℕ} {d : I → ℕ} {K : Type} [Field K]

/-- The length of path i is d i + 1. Internal vertex j follows step j. -/
abbrev Steps (d : I → ℕ) := Σ i, Fin (d i + 1)
abbrev Nodes (V : Type) (d : I → ℕ) := V ⊕ (Σ i, Fin (d i))

def source (a : I → V) (d : I → ℕ) (e : Steps d) : Nodes V d :=
  Fin.cases (.inl (a e.1)) (fun j ↦ .inr ⟨e.1,j⟩) e.2

def target (z : I → V) (d : I → ℕ) (e : Steps d) : Nodes V d :=
  Fin.lastCases (.inl (z e.1)) (fun j ↦ .inr ⟨e.1,j⟩) e.2

def diff (K : Type) [Field K] (a z : I → V) : (V → K) →ₗ[K] (I → K) :=
  LinearMap.pi fun i ↦ (LinearMap.proj (z i) : (V → K) →ₗ[K] K) - LinearMap.proj (a i)

def tension (K : Type) [Field K] (a z : I → V) := LinearMap.range (diff K a z)

def paths (K : Type) [Field K] (a z : I → V) (d : I → ℕ) :=
  tension K (source a d) (target z d)

def On (U : Space E) (a z : I → V) :=
  ∃ (d : I → ℕ) (f : Steps d → E), Injective f ∧ copies U f = paths (ZMod 2) a z d

def PathSum : Prop :=
  ∀ {I V K : Type} [Field K] (a z : I → V) (d : I → ℕ)
    (x : Nodes V d → K) (i : I),
    ∑ j, diff K (source a d) (target z d) x ⟨i,j⟩ =
      x (Sum.inl (z i)) - x (Sum.inl (a i))

def PathBalance : Prop :=
  ∀ {I V K : Type} [Field K] [Fintype I] (a z : I → V) (d : I → ℕ)
    (y : Steps d → K), y ∈ dual (paths K a z d) →
    ∀ i j, y ⟨i,j⟩ = y ⟨i,0⟩

def PathDual : Prop :=
  ∀ {I V K : Type} [Field K] [Fintype I] (a z : I → V) (d : I → ℕ),
    dual (paths K a z d) = copies (dual (tension K a z)) Sigma.fst

def Enumerate : Prop :=
  ∀ {S I : Type} [Fintype S] (r : S → I), Surjective r →
    ∃ (d : I → ℕ) (e : Steps d ≃ S), ∀ i, r (e i) = i.1

def Realize : Prop :=
  ∀ {E I V : Type} [Fintype E] [Fintype I] (U : Space E) (a z : I → V),
    Series U (tension (ZMod 2) a z) → On U a z

end GroupOptimization.GeneralDeltaIP.Subdivision
