import GeneralDeltaChallenges.CliqueExclusion
import GeneralDeltaChallenges.SignedCommon

/-! # Placing the pin classes in the incidence graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M E C : Type} {k l n s : ℕ} {A : Space E} {P : Set E} {tag : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M} {T : C → Set M} {q : Edge n → E}
    {p : M → M} {r : Fin n → M} {B X : Set (M ⊕ C)} {Y : Set M}
    {L : Fin n → Set (M ⊕ C)}

def stars (T : C → Set M) := arms T (fun _ _ _ ↦ True)

def ClassBranches : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C] {n : ℕ}
    (A : Space E) (P : Set E) (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits M)
    (q : Edge n → E) (p : M → M) (r : Fin n → M), ClassModel A P tag f q p r →
    (∀ i, (boundary A tag f i).ncard ≤ 3) →
    ∃ L : Fin n → Set (M ⊕ C), Full (stars (boundary A tag f)) L ∧
      ∀ i x, Sum.inl x ∈ L i ↔ p x = p (r i)

def retained (Y : Set M) : Set (M ⊕ C) := (Sum.inl '' Y)ᶜ

def DropCenters : Prop :=
  ∀ {M C : Type} [Fintype M] [Fintype C] (T : C → Set M) (X B : Set (M ⊕ C)),
    (∀ i, (T i).ncard ≤ 3) → B ⊆ Xᶜ → Closed (stars T) Xᶜ B →
    ∃ Y : Set M, Y.ncard ≤ 3*X.ncard ∧
      Closed (stars T) (retained Y) (B ∩ retained Y)

def TouchesOrdinary : Prop :=
  ∀ {M C : Type} [Fintype M] [Fintype C] {n : ℕ} (T : C → Set M)
    (L : Fin n → Set (M ⊕ C)), (∀ i, (T i).ncard ≤ 3) → 5 ≤ n → Full (stars T) L →
    ∀ i, ∃ x, Sum.inl x ∈ L i

def KeepBranches : Prop :=
  ∀ {V : Type} [Fintype V] {n s : ℕ} (G : Net V) (L : Fin n → Set V)
    (D B : Set V), Full G L → Closed G D (B ∩ D) →
    s + Dᶜ.ncard ≤ {i | (L i ∩ B).Nonempty}.ncard →
    ∃ a : Fin s ↪o Fin n, (∀ i, L (a i) ⊆ D) ∧ Full G (fun i ↦ L (a i) ∩ (B ∩ D))

end GroupOptimization.GeneralDeltaIP.Clique
