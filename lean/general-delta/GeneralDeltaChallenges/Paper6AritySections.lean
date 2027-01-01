import GeneralDeltaChallenges.Paper6ArityAssembly

/-! # Theorem 6.3(3), the same replacement on each original component -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open Gain.Reading Stable.Clause
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Splice

variable {I Y : Type} {t u : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n}

/-- The public sites of a component or union of components, with the
corresponding blocks and native columns. Every listed nonground endpoint
has the same membership as its block or native column. Isolated blocks
and zero columns can be assigned arbitrarily. -/
structure Section (A : Panel Y t h m n) (u : ℕ) where
  sites : Fin u ↪ Fin t
  keep : Finset I
  keepFixed : Finset Y
  labels : ∀ i j a, A.labels i j = some a → (i ∈ keep ↔ a.1 ∈ Set.range sites)
  first : ∀ y a, (A.fixed y).1 = some a → (y ∈ keepFixed ↔ a.1 ∈ Set.range sites)
  second : ∀ y a, (A.fixed y).2 = some a → (y ∈ keepFixed ↔ a.1 ∈ Set.range sites)

namespace Section

variable (S : Section A u)

def pull : Flag t → Flag u
  | none => none
  | some a => if h : a.1 ∈ Set.range S.sites then some (Classical.choose h,a.2) else none

def restrict : Panel (↥S.keepFixed) u (fun i : ↥S.keep ↦ h i)
    (fun i ↦ m i) (fun i ↦ n i) where
  block i := A.block i
  labels i := S.pull ∘ A.labels i
  fixed y := Prod.map S.pull S.pull (A.fixed y)

def keepOutput (R : ∀ i, Network (m i) (n i) (v i)) :=
  fun i : ↥S.keep ↦ R i

end Section

/-- The original physical and site restrictions use the very same local
output networks as the whole input. No search or choice of replacements
needs to be repeated on a component. -/
def Componentwise : Prop :=
  ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]
    {t : ℕ} {h m n v : I → ℕ}
    (A : Panel Y t h m n) (R : ∀ i, Network (m i) (n i) (v i)),
    A.Ready → (∀ i, (R i).Replaces (A.block i)) →
    ∀ {u : ℕ} (S : Section A u),
    ∃ f : Col (Y := ↥S.keepFixed) (S.keepOutput R) ≃
        Physical (fun i : ↥S.keep ↦ n i) (↥S.keepFixed),
      (⇑f = physical (S.keepOutput R)) ∧
      ∀ {s : ℕ} (e : Fin u ⊕ Fresh (S.keepOutput R) ≃ Fin s),
        Correct S.restrict (S.keepOutput R) e f

end Splice

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
