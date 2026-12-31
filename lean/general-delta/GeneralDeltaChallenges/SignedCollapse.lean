import GeneralDeltaChallenges.SignedBranches

/-! # Collapsing whole connected zero sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

def Net.image (G : Net V) (π : V → I) : Net I where
  adj i j b := i ≠ j ∧ ∃ x y, π x = i ∧ π y = j ∧ G.adj x y b
  ne := fun _ _ _ h ↦ h.1
  symm := by
    rintro i j b ⟨ne,x,y,h,g,k⟩
    exact ⟨ne.symm,y,x,g,h,G.symm k⟩

def LiftExtra : Prop :=
  ∀ {V I : Type} (G : Net V) (π : V → I) (k : ℕ),
    (∀ i, Connected G.clean (π ⁻¹' {i})) → Extra (G.image π) k → Extra G k

def Matched : Prop :=
  ∀ {V : Type} [Fintype V] (G : Net V) (T : Set V) (k : ℕ),
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.adj x y 0) →
    (∃ S : Fin k → Set V, (∀ i, Odd G T (S i)) ∧
      Pairwise (fun i j ↦ Disjoint (S i) (S j))) → Extra G k

def Snap (B : I → Set V) (r : I → V) (F : Set I) (π : V → V) : Prop :=
  (∀ i ∈ F, ∀ x ∈ B i, π x = r i) ∧
  (∀ x, (∀ i ∈ F, x ∉ B i) → π x = x)

def ClearToExtra : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (B : I → Set V)
    (r : I → V) (k : ℕ), Rooted G B r →
    ∀ (S : Fin (4*k) → Set V) (F : Set I),
    (∀ i, Odd G (Set.range r) (S i)) → Pairwise (fun i j ↦ Disjoint (S i) (S j)) →
    2*k+2 ≤ F.ncard → (∀ i, ∀ j ∈ F, Disjoint (S i) (B j)) → Extra G k

end GroupOptimization.GeneralDeltaIP.Signed
