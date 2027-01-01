import GeneralDeltaChallenges.TerminalWitness
import GeneralDeltaChallenges.TerminalBranch
import GeneralDeltaChallenges.TerminalBlock
import GeneralDeltaChallenges.RouteEnclose

/-! # Trace lines, enclosures, parity and triple reduction in Appendix C -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Relations Block Terminal Routing Function Signed
open scoped Classical

/-- C.2. The map m evaluates formal sums. The component F is taken in
the space of dependencies modulo B. The two readings are arbitrary
linear extensions from its trace in B. -/
def TraceLines : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] {E : Type} [Fintype E]
    (m : Bits E →ₗ[ZMod 2] K) (B : Submodule (ZMod 2) K) (F : Set E),
    Clique.Component (B.comap m) F →
    ∀ f g : K →ₗ[ZMod 2] ZMod 2,
      (∃ x ∈ (center (B.comap m) Fᶜ).map m, f x ≠ 0) →
      (∃ y ∈ (center (B.comap m) Fᶜ).map m, g y ≠ 0) →
      ∃ S ⊆ F, ∃ v ∈ B, lin ((fun i ↦ m (Pi.single i 1)) '' S) ⊓ B = lin {v} ∧
        f v = 1 ∧ g v = 1

/-- C.4. The last implication applies whenever a greatest minimum
enclosure is specified. -/
def Enclosures : Prop :=
  HitBound ∧ Corner ∧ LowUnion ∧ Largest ∧
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z A B : Set V) (v : V), Free G C Z → Least G C Z A B →
    (∀ X Y, Least G C Z X Y → X ⊆ A) → v ∉ A → Free G C (insert v Z)

/-- C.5. Edges are their binary endpoint columns. A rooted map fixes
the terminals and certifies paths in each fiber by the span of its
internal edges. For an ordinary graph take h to be the identity. -/
def OddCells : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] (S : Set K) (Q : Submodule (ZMod 2) K)
    (t : K →ₗ[ZMod 2] Bits M) (h : K →ₗ[ZMod 2] Bits (M ⊕ V)),
    Sketch S Q t h → (∀ U ⊆ free S h, U.Nonempty → 4 ≤ (gate S h U).ncard) →
    (∀ z : Bits (M ⊕ V), support z ⊆ free S h ∪ roots M V → (∑ i, z i) = 0 →
      3 ≤ wt z → ∃ g, Rooted S h g ∧ 4 ≤ wt (collapse g z)) ∧
    (Public Q t → ∀ x ∈ whole S Q, Traces (insert x S) Q t → wt (h x) ≤ 2)

/-- C.6. Weak means that every failed cut has the three stated properties.
A failure need not exist. -/
def TripleReduction : Prop :=
  ∀ {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] {M : Type} [Fintype M]
    (S : Set K) (Q : Submodule (ZMod 2) K) (t : K →ₗ[ZMod 2] Bits M),
    Public Q t → Traces S Q t → Weak S Q → Drawing S Q t

end GroupOptimization.GeneralDeltaIP.Astra.Regular
