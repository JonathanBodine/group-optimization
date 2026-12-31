import GeneralDeltaChallenges.MarkAdapt
import GeneralDeltaChallenges.MarkExterior
import GeneralDeltaChallenges.WingPin

/-! # Restoring the target blocks on the original label set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type} {n : ℕ}

def pad (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) (i : Fin n) : Set ι :=
  D i ∪ Set.range (f i)

structure Layout (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) : Prop where
  inj : ∀ i, Injective (f i)
  apart : ∀ i, Disjoint (D i) (Set.range (f i))
  separate : ∀ i j, i ≠ j → Disjoint (pad D f i) (pad D f j)

def collect (g : Fin n → Ports ι) (f : Fin n → Fin 3 → ι) :
    (ι → ZMod 2) →ₗ[ZMod 2] (Panel n → ZMod 2) where
  toFun x z := Sum.elim (fun k ↦ g z.1 k x) (fun j ↦ x (f z.1 j)) z.2
  map_add' x y := by
    ext ⟨i,k⟩
    cases k <;> simp
  map_smul' a x := by
    ext ⟨i,k⟩
    cases k <;> simp

def assembly (B : Submodule (ZMod 2) (ι → ZMod 2)) (D : Fin n → Set ι)
    (f : Fin n → Fin 3 → ι) (g : Fin n → Ports ι)
    (T : Submodule (ZMod 2) (Panel n → ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) :=
  (LinearMap.ker (restrictCoords (ZMod 2) (⋃ i, pad D f i)ᶜ) ⊓
    ⨅ i, (project B (D i)).comap (restrictCoords (ZMod 2) (D i))) ⊓
      T.comap (collect g f)

def AssemblyCost : Prop :=
  ∀ {ι : Type} [Fintype ι] {n : ℕ} (B : Submodule (ZMod 2) (ι → ZMod 2))
    (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) (g : Fin n → Ports ι)
    (T U : Submodule (ZMod 2) (Panel n → ZMod 2)),
    distance (assembly B D f g T) (assembly B D f g U) ≤ distance T U

def ManyFlags : Prop :=
  ∀ {ι : Type} [Fintype ι] {n : ℕ} (B : Submodule (ZMod 2) (ι → ZMod 2))
    (D : Fin n → Set ι) (f : Fin n → Fin 3 → ι) (g : Fin n → Ports ι)
    (b : Fin n → Bool),
    Layout D f → (∀ i, BadWing B (D i)) →
    (∀ i, Boundary B (D i) (g i) ∧ Local (D i) (g i)) →
      n ≤ Flag.nonregularity (assembly B D f g (shape b))

def Original : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] {n : ℕ}
    (B : Submodule (ZMod 2) (ι → ZMod 2)) (p : ι → C) (I : Set ι) (c : Fin n → C)
    (e f : Fin n → Fin 3 → ι) (g : Fin n → Ports ι) (H : Set ι),
    let D := fun i ↦ fiber p (c i)
    Pivots B p I → Layout D f → (∀ i, Adapts B (D i) I (e i) (g i)) →
    (∀ i, Disjoint H (D i)) →
      assembly B D f g (panel (center B I) H e f) =
        chop B (⋃ i, pad D f i)ᶜ ((I \ ⋃ i, D i) ∪ H)

end GroupOptimization.GeneralDeltaIP.Mark
