import GeneralDeltaChallenges.TerminalInduction

/-! # A terminal with just one physical column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {H : Submodule (ZMod 2) K} {T : Set K}
    {p : K →ₗ[ZMod 2] K} {e : K}

def Tip (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M)
    (c : K) (m : M) (χ : K →ₗ[ZMod 2] ZMod 2) :=
  c ∈ outside S Q ∧ (∀ x ∈ Q, χ x = t x m) ∧ χ c = 1 ∧ ∀ x ∈ S \ {c}, χ x = 0

def TipProject : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (c : K) (m : M) (χ : K →ₗ[ZMod 2] ZMod 2),
    Public Q t → Traces S Q t → Strong S Q → Tip S Q t c m χ →
    let p := (LinearMap.id : K →ₗ[ZMod 2] K) + χ.smulRight c
    let D := S \ {c}
    let B := Q.map p
    rk (whole D B) + 1 = rk (whole S Q) ∧ Strong D B ∧
    ∃ u : K →ₗ[ZMod 2] Bits M, Public B u ∧ Traces D B u ∧ ∀ x ∈ Q, u (p x) = t x

def TipDraw : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M) (c : K) (m : M) (χ : K →ₗ[ZMod 2] ZMod 2),
    Public Q t → Traces S Q t → Strong S Q → Tip S Q t c m χ →
    DrawThrough (rk (whole S Q) - 1) → Drawing S Q t

end GroupOptimization.GeneralDeltaIP.Terminal
