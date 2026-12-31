import GeneralDeltaChallenges.PatchworkTable

/-! # Separating physical parts and potential differences on disjoint neighborhoods -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision

variable {E I F V H : Type} {a z : E → V} {T : Relations.Rel F V}
    {q : F → H} {o : V} {N : I → Set V} {M : I → Set H} {L : I → Set E}

def labels (q : F → H) (M : I → Set H) (L : I → Set E) (i : I) : Set (F ⊕ E) :=
  Sum.inl '' (q ⁻¹' M i) ∪ Sum.inr '' L i

def Home (T : Relations.Rel F V) (q : F → H) (o : V) (N : I → Set V) (M : I → Set H) :=
  (∀ i, ∀ h ∈ M i, ∀ v, v ≠ o → meets T q h v → v ∈ N i) ∧
  ∀ i j h v w, v ∈ N i → w ∈ N j → v ≠ o → w ≠ o →
    meets T q h v → meets T q h w → i = j

def Edges (a z : E → V) (N : I → Set V) (L : I → Set E) :=
  (∀ i, ∀ e ∈ L i, a e ∈ N i ∧ z e ∈ N i) ∧
  ∀ i j e, a e ∈ N i → z e ∈ N j → i = j

def SplitProjections : Prop :=
  ∀ {E I F V H : Type} [Fintype F] [Fintype V] [Fintype H]
    (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
    (N : I → Set V) (M : I → Set H) (L : I → Set E),
    Faithful T → EvenMarks T → Supports T q →
    Pairwise (fun i j ↦ Disjoint (N i) (N j)) →
    Pairwise (fun i j ↦ Disjoint (M i) (M j)) →
    Home T q o N M → Edges a z N L →
      IndependentProjections (display a z T) (labels q M L)

def SplitSections : Prop :=
  ∀ {E I F V H : Type} [Fintype F] [Fintype V] [Fintype H]
    (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
    (N : I → Set V) (M : I → Set H) (L : I → Set E),
    Faithful T → EvenMarks T → Supports T q →
    Pairwise (fun i j ↦ Disjoint (N i) (N j)) →
    Pairwise (fun i j ↦ Disjoint (M i) (M j)) →
    Home T q o N M → Edges a z N L →
    (∀ u : Bits V, u o = 0 → (∀ e, e ∉ ⋃ i, L i → diff (ZMod 2) a z u e = 0) →
      ∀ v, v ∉ ⋃ i, N i → u v = 0) →
      IndependentSections (display a z T) (labels q M L)

end GroupOptimization.GeneralDeltaIP.Patchwork
