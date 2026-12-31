import GeneralDeltaChallenges.MarkExterior

/-! # Minors that retain the specified labelled triples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι κ C : Type}

def Tagged (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (r : C → Fin 3 → κ) : Prop :=
  ∃ (f : κ → ι) (H : Set ι), Injective f ∧ (∀ i, f i ∉ H) ∧
    (∀ c j, f (r c j) = e c j) ∧ V = Replication.copies (center B H) f

variable [Fintype C]

structure Frame (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι) : Prop where
  many : 6 ≤ Fintype.card C
  separate : Separated e univ
  inj : ∀ c, Injective (e c)
  sums : ∀ c, SumLaw B (e c)
  links : Links B e univ 0

structure Smallest [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    : Prop extends Frame B e where
  least : ∀ {κ : Type} [Fintype κ] (V : Submodule (ZMod 2) (κ → ZMod 2))
    (r : C → Fin 3 → κ), Tagged B e V r → Links V r univ 0 → Fintype.card ι ≤ Fintype.card κ

def Minimize : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι), Regular B → Frame B e →
    ∃ (κ : Type) (_ : Fintype κ) (V : Submodule (ZMod 2) (κ → ZMod 2))
      (r : C → Fin 3 → κ), Regular V ∧ Tagged B e V r ∧ Smallest V r

def Transport : Prop :=
  ∀ {ι κ C : Type} (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (r : C → Fin 3 → κ) (L : Finset C) (n : ℕ),
    Tagged B e V r → Exhibits V r L n → Exhibits B e L n

def Rigid : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι), Smallest B e → InternalFour B

end GroupOptimization.GeneralDeltaIP.Mark
