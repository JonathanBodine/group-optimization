import GeneralDeltaChallenges.ReadoutSeven

/-! # D.46–47. Fano minors and triangular layers -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Relations Binary Readout GroupOptimization.GeneralDeltaIP.Flag
open scoped Classical

def hasFano {X E : Type} (f : X → Bits E) :=
  ∀ U, Readout.presents U f → ∃ V, Readout.presents V seven ∧ HasMinor U V

def FanoGadgets : Prop :=
  hasFano cycle ∧ ∀ p : Equiv.Perm (Fin 3), hasFano (ladder p)

variable {E A : Type} [AddCommGroup A] [Module (ZMod 2) A]

/-- All linear functionals on the column space, evaluated on the columns. -/
def represented (x : E → A) : Space E :=
  LinearMap.range ({
    toFun := fun f : A →ₗ[ZMod 2] ZMod 2 ↦ f ∘ x
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } :
      (A →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] Bits E)

def later {n : ℕ} (D : Fin n → Set E) (i : Fin n) := {e | ∃ j, i < j ∧ e ∈ D j}

/-- Only the action of the component projection on the present and
later blocks matters. Off-diagonal terms can be any combination of
later columns. No condition on the other physical columns is needed. -/
def TriangularLayers : Prop :=
  ∀ {E A : Type} [Fintype E] [AddCommGroup A] [Module (ZMod 2) A]
    {n : ℕ} (x : E → A) (D : Fin n → Set E) (P : Fin n → Module.End (ZMod 2) A),
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) →
    (∀ i, ∀ e ∈ later D i, P i (x e) = 0) →
    (∀ i, ∀ e ∈ D i, x e - P i (x e) ∈ Submodule.span (ZMod 2) (x '' later D i)) →
    (Finset.univ.filter fun i ↦ ¬ Regular (represented fun e : D i ↦ P i (x e))).card ≤
      nonregularity (represented x)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
