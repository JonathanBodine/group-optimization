import GeneralDeltaChallenges.ExteriorVertex

/-! # Tests obtained by pinning the complement of a basis -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

def observe (T : Relations.Rel E M) (D : Set E) (q : J → E) :=
  retain q (center T (Sum.inl '' Dᶜ))

def rowMap [Fintype J] (f : J → Bits M) : Bits J →ₗ[ZMod 2] Bits M :=
  Matrix.vecMulLinear (of f)

def table [Fintype J] [Fintype M] (f : J → Bits M) : Relations.Rel J M :=
  dual (display ⊤ (rowMap f))

def TableSpec : Prop :=
  ∀ {J M : Type} [Fintype J] [Fintype M] (f : J → Bits M) (b : Bits J) (x : Bits M),
    Sum.elim b x ∈ table f ↔ ∀ j, b j = f j ⬝ᵥ x

def Pinned : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (W : Space E)
    (H : Bits E →ₗ[ZMod 2] Bits M) (D : Set E) (v : E → Bits E),
    dual T = display W H → IdentityRows W D v →
    ∀ (b : Bits E) (x : Bits M), (∀ i ∉ D, b i = 0) →
      (Sum.elim b x ∈ T ↔ ∀ i ∈ D, b i = H (v i) ⬝ᵥ x)

def Observation : Prop :=
  ∀ {E M J : Type} [Fintype E] [Fintype M] [Fintype J] (T : Relations.Rel E M)
    (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (D : Set E) (v : E → Bits E) (q : J → E),
    dual T = display W H → IdentityRows W D v → Set.range q ⊆ D →
    observe T D q = table (H ∘ v ∘ q)

end GroupOptimization.GeneralDeltaIP.Exterior
