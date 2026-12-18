module

public import GroupOptimization.Local.Cyclic
public import GroupOptimization.Local.Reversions
public import GroupOptimization.Local.Paid

/-!
# Transversals for local p-group choices without uncrossing

Paper I, Proposition C.3, structural upper bound. The default label alone
suffices. The stronger simultaneous uncrossing condition is needed only
to classify the examples witnessing sharpness.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset GroupOptimization.Positive.Local.Prime
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G]
variable {d p N : ℕ} {L D : Finset (Finset V)} {M : Menu V G ι d} {J : Finset ι}
variable {F : Finset V → ℝ} {X : Finset V}

/-- Precisely the structural conditions prior to uncrossing in Section 6. -/
structure Admissible (M : Menu V G ι d) (L : Finset (Finset V)) (J : Finset ι) : Prop where
  modular : Modular L M.base
  ordered : ∀ j ∈ J, ∀ i, Ordered L (M.chain j i)
  depends : ∀ j ∈ J, ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → M.Same j X Y →
    M.defaultLabel j X = M.defaultLabel j Y ∧ M.offer j X = M.offer j Y
  nonneg : ∀ j ∈ J, ∀ ⦃X a p⦄, X ∈ L → M.offer j X a p → 0 ≤ p
  defaults : ∀ j ∈ J, ∀ ⦃X⦄, X ∈ L → M.offer j X (M.defaultLabel j X) 0

namespace Admissible

theorem reads (h : M.Admissible L J) (j : ι) (hj : j ∈ J) : Reads L d (M.defaultLabel j) :=
  ⟨M.chain j, h.ordered j hj, fun _ hx _ hy he ↦ (h.depends _ hj hx hy he).1⟩

variable [Fact p.Prime]

/-- The degree claim of Appendix C for the total default label. -/
theorem degree (h : M.Admissible L J) (H : Filtration p G N) (hd : 1 ≤ d)
    (hL : UnionInterClosed L) (h0 : ∅ ∈ L) : Budget H L d (M.total J) :=
  (Budget.modular hL h0 hd h.modular).add_sum h.reads

end Admissible

end GroupOptimization.Positive.Local.Menu
