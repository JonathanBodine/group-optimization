import Challenges.DeltaModularIP.Shared.CliqueBounds
import GroupOptimization.DeltaModularIP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Section 7. Large cliques, grids and walls

Coordinates of minors retain their element labels. A sequence has ground sets E i
which may vary with i. We number its terms from zero, so the minimality threshold
for term i in Proposition 7.3 is i + 1.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2

namespace Cliques

variable {E Θ I W K : Type} [Field K] [AddCommGroup W] [Module 𝔽₂ W]

/-- Section 7, conventions. A family of binary columns represents the evaluations
of all linear forms on those columns. -/
def Represents (x : E → W) (V : BinarySpace E) : Prop :=
  ∀ y, y ∈ V ↔ ∃ α : W →ₗ[𝔽₂] 𝔽₂, ∀ e, y e = α (x e)

/-- Proposition 7.2. On the unchanged shore, compare the projection and section
in the original labels. The section sets every coordinate of S' to zero. -/
def Unchanged {S' : Type} (S : Set E) (L : Submodule K (E → K))
    (L' : Submodule K (S' ⊕ ↥(Sᶜ) → K)) : Prop :=
  L'.map (read K Sum.inr) = proj L Sᶜ ∧
    (L' ⊓ LinearMap.ker (read K Sum.inl)).map (read K Sum.inr) = sect L Sᶜ

/-- Proposition 7.3. Unbounded distance (ordinary or symmetric) among
binary reductions with maximal-minor ratio at most D. -/
def Unbounded (δ : ∀ {X : Type}, BinarySpace X → ℕ) (D : ℕ) : Prop :=
  ∀ n : ℕ, ∃ (X : Type) (_ : Fintype X) (L : RationalSpace X), μ L ≤ D ∧ n ≤ δ (bin L)

/-- Proposition 7.3. Minimize the number of elements at the given threshold. -/
def Minimal [Fintype E] (D n : ℕ) (L : RationalSpace E) : Prop :=
  μ L ≤ D ∧ n ≤ sdreg (bin L) ∧ ∀ (X : Type) [Fintype X] (M : RationalSpace X),
    μ M ≤ D → n ≤ sdreg (bin M) → Nat.card E ≤ Nat.card X

/-- Proposition 7.3(i)–(iii). The two layer bounds, divergence of distance
and size, and the same small-shore bound throughout the sequence. -/
def SequenceBounds {E : ℕ → Type} [∀ i, Fintype (E i)]
    (V : ∀ i, BinarySpace (E i)) (k : ℕ) (s : ℕ → ℕ) : Prop :=
  (∀ i, layers (V i) ≤ k ∧ layers (dual (V i)) ≤ k) ∧
    Tendsto (fun i ↦ dreg (V i)) atTop atTop ∧
    Tendsto (fun i ↦ Nat.card (E i)) atTop atTop ∧
    Monotone s ∧ (∀ q, 0 < s q) ∧ ∀ i, SmallSides (V i) s

/-- Theorem 7.4. The columns indexed by Q are precisely the distinct pairs
on Θ. All other columns S e are even and the clique spans V. -/
def SpanningClique [Fintype Θ] (V : BinarySpace E) (Q : Set E) (S : E → Θ → 𝔽₂) : Prop :=
  Represents S V ∧ finrank 𝔽₂ V + 1 = Nat.card Θ ∧ (∀ e, S e ∈ ev Θ) ∧
    Set.BijOn S Q {x | (support x).ncard = 2}

/-- Proposition 7.9. On the selected sequence, one bound d controls the
dimensions and the order in (d). Clause (c) is uniform over all enclosures
of each fixed order, for the very same models as in (b) and (d). -/
def Localized {E : ℕ → Type} (V : ∀ i, BinarySpace (E i)) (Q : ∀ i, Set (E i))
    (Θ : ℕ → Type) (a : ℕ) : Prop :=
  ∃ (V' : ∀ i, BinarySpace (E i)) (H : ∀ i, Hub (E i)) (d : ℕ) (m : ℕ → ℕ)
    (M : ∀ i, CliqueModel (H i).adjacency (m i)),
    (∀ i, dist (V i) (V' i) ≤ a ∧ Nonempty ((H i).O ↪ Θ i) ∧
      (H i).Presentation (V' i) d ∧ (H i).Groups) ∧
    Tendsto m atTop atTop ∧
    (∀ ω N : ℕ, ∀ᶠ i in atTop, ∀ I, (H i).Enclosure (M i) ω I →
      N ≤ (H i).survivors (Q i) I) ∧
    ∀ i, (H i).Local (M i) d

end Cliques
end GroupOptimization.DeltaModularIP
end
