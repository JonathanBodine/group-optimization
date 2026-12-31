import GeneralDeltaChallenges.ShoreCompile

/-! # Coordinates for the global matrices of a partition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

def rowKeys {f : ℕ} (ρ : Fin f ≃ Rows p) : Value :=
  .vec f fun j ↦ .pair (.idx (ρ j).1.val) (.idx (ρ j).2.val)

def Position : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
    {e : ∀ i, Fin (n i) ≃ Cells (S i)} {x : ∀ i, Fin (n i)},
    SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ .idx (x i).val) →
    (∀ i, ⇑(e i).symm = physical (S i)) →
    ∃ (a : ∀ i, Fin (n i)) (j : ∀ i, Domain (S i) (a i)),
      (∀ i, e i (x i) = .inl ⟨a i,j i⟩) ∧
      SP E (fun i ↦ .idx (a i).val) ∧ SP E (fun i ↦ .idx (j i).val)

def Keys : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
    {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)},
    SP E (fun i ↦ blocks (S i) (D i)) → (∀ i j, p i j ≤ n i) →
    ∃ (f : Ω → ℕ) (ρ : ∀ i, Fin (f i) ≃ Rows (p i)),
      (∀ i, f i ≤ n i * n i) ∧ SP E (fun i ↦ rowKeys (ρ i))

def ToPorts : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
    {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)} {e : ∀ i, Fin (n i) ≃ Cells (S i)},
    SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ blocks (S i) (D i)) →
    (∀ i, ⇑(e i).symm = physical (S i)) →
    SP E (fun i ↦ .integerMatrix ((send (D i)).submatrix (e i) (ports (n i)))) ∧
    SP E (fun i ↦ .integerMatrix ((receive (D i)).submatrix (ports (n i)) (e i)))

def Private : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
    {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)} {e : ∀ i, Fin (n i) ≃ Cells (S i)}
    {f : Ω → ℕ} {ρ : ∀ i, Fin (f i) ≃ Rows (p i)},
    SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ blocks (S i) (D i)) →
    (∀ i, ⇑(e i).symm = physical (S i)) → SP E (fun i ↦ rowKeys (ρ i)) →
    SP E (fun i ↦ .integerMatrix ((privateMat (base (D i)) Empty).submatrix (ρ i) (e i)))

end GroupOptimization.GeneralDeltaIP.Shore
