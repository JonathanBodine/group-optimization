import GeneralDeltaChallenges.MarkLayout

/-! # Comparing the actual and exhibited panels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

/-- All operations on non-target labels can be performed on both
sides, with target indices still pointing to the original blocks. -/
def LiftPanel : Prop :=
  ∀ {ι C : Type} [Fintype ι] {n : ℕ} (A : Submodule (ZMod 2) (ι → ZMod 2))
    (p : ι → C) (M : Finset C) (X : Set ι) (e : ↥M → Fin 3 → ι) (r : ↥M → Fin 3 → ↥X)
    (V : Submodule (ZMod 2) (↥X → ZMod 2)) (L : Finset ↥M),
    Compression p M X e r → (∀ c j, e c j ∈ fiber p c.val) → Exhibits V r L n →
    ∃ (τ : Fin n → ↥M) (f : Fin n → Fin 3 → ι) (H : Set ι) (b : Fin n → Bool),
      Layout (fun i ↦ fiber p (τ i).val) f ∧ (∀ i, Disjoint H (fiber p (τ i).val)) ∧
        distance (panel A H (e ∘ τ) f) (shape b) ≤ distance (project A X) V

def Count : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] {n : ℕ}
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I : Set ι) (M : Finset C)
    (X : Set ι) (e : ↥M → Fin 3 → ι) (r : ↥M → Fin 3 → ↥X)
    (V : Submodule (ZMod 2) (↥X → ZMod 2)) (L : Finset ↥M),
    Pivots B p I → (∀ c ∈ M, BadWing B (fiber p c)) →
    (∀ c : ↥M, ReadsAll (center B I) (fiber p c.val) (e c)) → Compression p M X e r →
    Exhibits V r L n → n ≤ Flag.nonregularity B + 2 * distance (project (center B I) X) V

def Bounded : Prop := Exteriors → MarkBound

end GroupOptimization.GeneralDeltaIP.Mark
