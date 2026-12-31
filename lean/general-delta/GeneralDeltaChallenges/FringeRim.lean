import GeneralDeltaChallenges.FringeEdit

/-! # A single common potential for all shared vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fringe

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice PotentialTable TableRegion Subdivision Patchwork

variable {E I F V H : Type} {U Z : Space E} {A S B : Set E}
    {a z : E → V} {T : Relations.Rel F V} {q : F → H} {o : V}

def roomLabels (q : F → H) (M : Set H) (L : Set E) : Set (F ⊕ E) :=
  Sum.inl '' (q ⁻¹' M) ∪ Sum.inr '' L

structure Rim (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
    (M : Set H) (L B : Set E) (N : Set V) (c : V) : Prop where
  subset : B ⊆ L
  edge : ∀ e ∈ L, a e ∈ N ∧ z e ∈ N
  inner : ∀ h ∈ M, ∀ v, v ≠ o → meets T q h v → v ∈ N
  outer : ∀ u : Bits V, (∀ e ∈ B, diff (ZMod 2) a z u e = 0) →
    (∀ e ∉ L, (a e ∈ N → u (a e) = u c) ∧ (z e ∈ N → u (z e) = u c)) ∧
    ∀ h ∉ M, ∀ v ∈ N, v ≠ o → meets T q h v → u v = u c

def Mask : Prop :=
  ∀ {E F V H : Type} [Fintype F] [Fintype V] [Fintype H]
    (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
    (M : Set H) (L B : Set E) (N : Set V) (c : V),
    Faithful T → Supports T q → Rim a z T q o M L B N c →
    ∀ x : Bits (F ⊕ E), ∀ u : Bits V, u o = 0 → u c = 0 →
    Sum.elim (phys F E x) u ∈ dual T → diff (ZMod 2) a z u = marks F E x →
    (∀ e ∈ B, x (.inr e) = 0) → (roomLabels q M L).indicator x ∈ display a z T

def OneEdit : Prop :=
  ∀ {E F V H : Type} [Fintype E] [Fintype F] [Fintype V] [Fintype H]
    (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
    (M : Set H) (L B : Set E) (N : Set V) (c : V),
    Faithful T → EvenMarks T → Supports T q → Rim a z T q o M L B N c →
    ∃ Z, display a z T ≤ Z ∧ distance (display a z T) Z ≤ 1 ∧
      project Z (roomLabels q M L) = project (display a z T) (roomLabels q M L) ∧
      Protected Z (roomLabels q M L) (Sum.inr '' B)

def Protect : Prop :=
  ∀ {E I F V H : Type} [Fintype E] [Fintype I] [Fintype F] [Fintype V] [Fintype H]
    (a z : E → V) (T : Relations.Rel F V) (q : F → H) (o : V)
    (M : Set H) (L B : Set E) (N : Set V) (c : V) (U : Space I) (e : F ⊕ E ≃ I) (b : ℕ),
    Faithful T → EvenMarks T → Supports T q → Rim a z T q o M L B N c →
    distance (copies U e) (display a z T) ≤ b →
    ∀ A : Set (roomLabels q M L), Disjoint A (Subtype.val ⁻¹' (Sum.inr '' B)) →
    Compass.Nearby U (project (display a z T) (roomLabels q M L)) (e ∘ Subtype.val) A (b+1)

end GroupOptimization.GeneralDeltaIP.Fringe
