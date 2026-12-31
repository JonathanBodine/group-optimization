import GeneralDeltaChallenges.InterpolationMinimal

/-! # Transport from a nearest sparse failure to laminar rows on all bases -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def nested (x y : Bits I) :=
  support x ⊆ support y ∨ support y ⊆ support x ∨ Disjoint (support x) (support y)

def laminar (f : J → Bits I) (D : Set J) := ∀ i ∈ D, ∀ j ∈ D, nested (f i) (f j)

def laminarCost (f : J → Bits I) (D : Set J) (k : ℕ) :=
  ∃ g : J → Bits I, laminar g D ∧ finrank (ZMod 2) (rows (f - g) D) ≤ k

def forest (W : Space J) (H : Bits J →ₗ[ZMod 2] Bits L) (D : Set J) (k : ℕ) :=
  ∀ v, IdentityRows W D v → laminarCost (H ∘ v) D k

def uniformBound (k : ℕ) := k + pivotBound k + 1

def Relabel : Prop :=
  ∀ {J : Type} [Fintype J] (W : Space J) (D R : Set J), chart W D → chart W R →
    ∃ l : R ≃ D, (∀ i : R, i.val ∈ D → (l i).val = i.val) ∧
      (∀ i : R, i.val ∉ D → (l i).val ∉ R)

def LiftRank : Prop :=
  ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (f : J → Bits L) (D : Set J) (d : Bits L →ₗ[ZMod 2] Bits I),
    finrank (ZMod 2) (LinearMap.ker d) ≤ 1 →
    finrank (ZMod 2) (rows f D) ≤ finrank (ZMod 2) (rows (d ∘ f) D) + 1

def PullLaminar : Prop :=
  ∀ {J L : Type} [Fintype J] [Fintype L] (f g : J → Bits L) (D R : Set J)
    (l : R ≃ D) (k n : ℕ), laminarCost f D k →
    finrank (ZMod 2) (rows (fun i : R ↦ g i.val - f (l i).val) Set.univ) ≤ n →
    laminarCost g R (k+n)

def Uniform : Prop :=
  ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (W : Space J) (H : Bits J →ₗ[ZMod 2] Bits L) (d : Bits L →ₗ[ZMod 2] Bits I)
    (k : ℕ), finrank (ZMod 2) (LinearMap.ker d) ≤ 1 →
    (∀ D, chart W D → low W (d.comp H) D k ∨ forest W H D k) →
    (∀ D, chart W D → low W (d.comp H) D k) ∨
    (∀ D, chart W D → forest W H D (uniformBound k))

end GroupOptimization.GeneralDeltaIP.Interpolation
