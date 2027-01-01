import GeneralDeltaChallenges.CliqueChooseRegion
import GeneralDeltaChallenges.CliqueArms
import GeneralDeltaIP.CliqueChooseRegion.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical


abbrev Word (k : ℕ) := Relations.Bits (Fin k)

variable {M C : Type} {k : ℕ}

def net (T : C → Set M) (h : C → M → Word k) (p : M ⊕ C → Word k) (g : Word k) :
    Net (M ⊕ C) :=
  arms T (fun i x a ↦ a = 0 ∧ h i x + p (.inr i) + p (.inl x) = g)

def Valid (good : C → (M → Word k) → Prop) (h : C → M → Word k) :=
  ∀ i, good i (h i)

def Saturated (T : C → Set M) (good : C → (M → Word k) → Prop) (Γ : Space (Fin k))
    (t : ℕ) :=
  ∃ (h : C → M → Word k) (p : M ⊕ C → Word k) (D : Fin t → Set (M ⊕ C)),
    Valid good h ∧ (∀ i, (D i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (D i) (D j)) ∧
    (∀ i, Signed.Connected (net T h p 0) (D i)) ∧
    ∀ i j, i ≠ j → ∀ γ ∈ Γ, Joins (net T h p γ) (D i) (D j) 0

structure Supply (T : C → Set M) (good : C → (M → Word k) → Prop)
    (proj : Space (Fin k) → Word k →ₗ[ZMod 2] Word k)
    (offers : Space (Fin k) → Fin k → C → M → ZMod 2 → Prop) : Prop where
  live : ∀ i, ∃ h, good i h
  shift : ∀ i h, good i h → ∀ z, good i (fun x ↦ h x + z)
  kernel : ∀ Γ, LinearMap.ker (proj Γ) = Γ
  down : ∀ Γ β h, Valid good h → ∃ z : C → ZMod 2,
    Allowed T (offers Γ β) (fun i x ↦ proj Γ (h i x) β + z i)
  up : ∀ Γ β w, Allowed T (offers Γ β) w →
    ∃ (u v w' : C → M → Word k) (z : C → ZMod 2), Valid good u ∧ Valid good v ∧
      Valid good w' ∧ ∀ i, ∀ x ∈ T i, w i x = proj Γ (u i x + v i x + w' i x) β + z i

def ChooseRegion : Prop :=
  ∀ k t : ℕ, ∃ z : ℕ, ∀ s : ℕ, 5 ≤ s → ∃ n ≥ s, ∀ D : ℕ,
    ∀ {M C : Type} [Fintype M] [Fintype C] (T : C → Set M) (R : Set M)
      (good : C → (M → Word k) → Prop) (proj : Space (Fin k) → Word k →ₗ[ZMod 2] Word k)
      (offers : Space (Fin k) → Fin k → C → M → ZMod 2 → Prop)
      (L : Fin n → Set (M ⊕ C)),
    (∀ i, (T i).ncard ≤ 3) → (∀ i, T i ⊆ R) → Supply T good proj offers →
    Full (stars T) L →
    (∀ Γ : Space (Fin k), D < Module.finrank (ZMod 2) Γ → ¬ Saturated T good Γ t) →
    ∃ (Γ : Space (Fin k)) (Y : Set M) (B : Set (M ⊕ C)) (a : Fin s ↪o Fin n),
      Module.finrank (ZMod 2) Γ ≤ D ∧ Y ⊆ R ∧ Y.ncard ≤ z ∧ B ⊆ retained Y ∧
      Closed (stars T) (retained Y) B ∧
      (∀ β, ∃ p, Balanced (arms T (offers Γ β)) B p) ∧
      (∀ i, L (a i) ⊆ retained Y) ∧ Full (stars T) (fun i ↦ L (a i) ∩ B)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
