import GeneralDeltaChallenges.BorderPivot
import GeneralDeltaChallenges.PairDualBound
import GeneralDeltaChallenges.AlignmentLocal

/-! # 9.2 and D.28, D.35, D.39–D.42. Labelled minors and admissible paths -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk
open Binary Function Module Relations Block PairRepair Strip Border Timed
open scoped Classical

def WidthBound (h w : ℕ) : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
    (A : Chart R C S T), Fintype.card S ≤ h → Fintype.card T ≤ h →
    valid A → linearWidth (normalized A) ≤ w

/-- Any specified chart bound works. No minimum size on the terminal set.
Binary matroids are presented by their row spaces, with labelled minor
equality tested by equality of the corresponding spaces. -/
def UniquePartitions : Prop :=
  ∀ h w : ℕ, 1 ≤ h → WidthBound h w →
    ∀ {I : Type} [Fintype I] (U : Space I) (A D : Set I),
      A.ncard ≤ h → uniqueOn U A Aᶜ D → linearWidth U ≤ w+2*h

def reduced {I : Type} (A D B : Set I) (v : I → Bits I) :
    Chart D ↥((D ∪ A)ᶜ : Set I) ↥(A \ B) B :=
  ⟨fun i j ↦ v i.val j.val,fun i j ↦ v i.val j.val,fun j t ↦ v t.val j.val⟩

def UniqueCharts : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A D : Set I), uniqueOn U A Aᶜ D →
    onto U D ∧ ∀ B ⊆ A, chart (response U D A) (Subtype.val ⁻¹' B) →
      chart U (D ∪ B) ∧ ∃ v, Frame U A D B v ∧
      (∀ u, Frame U A D B u → valid (reduced A D B u) ∧
       linearWidth U ≤ linearWidth (normalized (reduced A D B u)) + 2*A.ncard)

def AdmissiblePaths : Prop :=
  ∀ h : ℕ, 1 ≤ h → (∀ w, ¬ WidthBound h w) →
    ∀ d : ℕ, 2 ≤ d → ∃ P : Data (Fin (d+1)) (Fin d) (Fin h) (Fin h),
      path P ∧ admissible P

def LocalTests : Prop :=
  ∀ {R C S T : Type} [Fintype S] [Fintype T] (A : Data R C S T),
    admissible A → Alignment.Local A

/-- Stronger than the local constraints on exchanges and alignment.
Finite borders already rule out a single two-way induced path. -/
def NoLine : Prop :=
  ∀ {R C S T : Type} [Fintype S] [Fintype T] (A : Data R C S T),
    admissible A → ∀ u v, ¬ Cross.line A u v

def PairReadings : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {n : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (P : Signal.Road n S T), Fintype.card S ≤ h → Fintype.card T ≤ h →
    path P → admissible P → ∃ M : Mates.Matching n, (Mates.breaks M).ncard ≤ k ∧
      finrank (ZMod 2) (Submodule.span (ZMod 2) (PairDual.differences P M)) ≤ k

end GroupOptimization.GeneralDeltaIP.Astra.Disk
