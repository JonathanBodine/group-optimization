import GeneralDeltaChallenges.AstraRegularGPaths

/-! # Theorem 7.6. Complete group-labelled minors

We use the shifted branch model of Geelen and Gerards, *Excluding a
group-labelled graph*, JCTB 99 (2009), 247–253, doi:10.1016/j.jctb.2008.07.003,
Lemma 2.4. Shifts are by the negatives of the potentials below. The branch
sets must be connected by zero edges. Crossing edges are identified by their
original indices, with orientation retained. The complete graph has an edge
for each ordered pair of different vertices and each prescribed label.
Loops form separate blocks and cannot carry any of the crossing edges.
We thus describe blocks with at least two vertices by their vertex sets. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

structure Graph (Γ V E : Type) where
  tail : E → V
  head : E → V
  gain : E → Γ

variable {Γ V E I : Type} [AddCommGroup Γ]

def Graph.label (G : Graph Γ V E) (p : V → Γ) (e : E) :=
  p (G.tail e) + G.gain e - p (G.head e)

def Graph.net (G : Graph Γ V E) (p : V → Γ) : Net Γ V where
  adj x y b := x ≠ y ∧ ∃ e, (G.tail e = x ∧ G.head e = y ∧ G.label p e = b) ∨
    (G.tail e = y ∧ G.head e = x ∧ G.label p e = -b)
  ne := fun _ _ _ h ↦ h.1
  symm := by
    rintro x y b ⟨ne,e,h|h⟩
    · exact ⟨ne.symm,e,.inr (by simpa using h)⟩
    · exact ⟨ne.symm,e,.inl h⟩

def Net.zeros (N : Net Γ V) : Net Γ V where
  adj x y b := N.adj x y b ∧ b = 0
  ne := fun _ _ _ h ↦ N.ne h.1
  symm := fun _ _ _ h ↦ ⟨N.symm h.1,by rw [h.2,neg_zero]⟩

structure Branches (N : Net Γ V) (C : I → Set V) : Prop where
  active : ∀ i, (C i).Nonempty
  apart : Pairwise fun i j ↦ Disjoint (C i) (C j)
  conn : ∀ i, Connected N (C i)

def Underlying (G : Graph Γ V E) (m : ℕ) :=
  ∃ C : Fin m → Set V, Branches (G.net 0) C ∧
    ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, ∃ b, (G.net 0).adj x y b

def Links (G : Graph Γ V E) (p : V → Γ) (C : I → Set V) (R : Set E) (L : AddSubgroup Γ) :=
  ∀ i j, i ≠ j → ∀ b ∈ L, ∃ e ∈ R, G.tail e ∈ C i ∧ G.head e ∈ C j ∧ G.label p e = b

/-- Distinct ordered pairs or labels necessarily use distinct edges.
The cardinality condition therefore makes the edge set exact. -/
def Clique (G : Graph Γ V E) (L : AddSubgroup Γ) (m : ℕ) (R : Set E) :=
  ∃ (p : V → Γ) (C : Fin m → Set V), Branches (G.net p).zeros C ∧ Links G p C R L ∧
    R.ncard = m * (m-1) * Nat.card L

def TwoConnected (N : Net Γ V) (B : Set V) :=
  B.Nontrivial ∧ Connected N B ∧ ∀ x, Connected N (B \ {x})

def IsBlock (N : Net Γ V) (D B : Set V) :=
  B ⊆ D ∧ TwoConnected N B ∧ ∀ C ⊆ D, TwoConnected N C → B ⊆ C → C ⊆ B

def Majority (G : Graph Γ V E) (D B : Set V) (R : Set E) :=
  IsBlock (G.net 0) D B ∧
    R.ncard < 2 * {e ∈ R | G.tail e ∈ B ∧ G.head e ∈ B ∧ G.tail e ≠ G.head e}.ncard

def BalancedOn (G : Graph Γ V E) (L : AddSubgroup Γ) (B : Set V) :=
  ∃ p, ∀ e, G.tail e ∈ B → G.head e ∈ B → G.tail e ≠ G.head e → G.label p e ∈ L

def GainClique : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ] (n : ℕ), 1 ≤ n →
    (∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph Γ V E) (L : AddSubgroup Γ) (R : Set E),
      Clique G L (32*n*(Fintype.card Γ)^2) R →
      (∃ X : Set V, X.ncard < 8*n*(Fintype.card Γ)^2 ∧
        ∃ B, Majority G Xᶜ B R ∧ (∀ C, Majority G Xᶜ C R → C = B) ∧ BalancedOn G L B) ∨
      ∃ M : AddSubgroup Γ, L < M ∧ ∃ S ⊆ R, Clique G M n S) ∧
    ∃ l, ∀ {V E : Type} [Fintype V] [Fintype E] (G : Graph Γ V E), Underlying G l →
      ∃ S, Clique G ⊥ n S

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
