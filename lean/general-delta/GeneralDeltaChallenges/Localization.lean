import GeneralDeltaChallenges.Atoms
import GeneralDeltaChallenges.RootCount

/-!
# Localization of marked packing on cuts with three trace entries

An original coordinate has unit capacity. Auxiliary coordinates have
no capacity bound. A region restricts both kinds of coordinates.
Its boundary only needs to detect atoms meeting both shores.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

variable {N n e : ℕ}

structure Arena (N n e : ℕ) where
  E : Matrix (Fin e) (Fin n) ℤ
  tu : E.IsTotallyUnimodular
  full : LinearIndependent ℚ (overQ E).row
  π : Fin N → Fin n
  c : Fin N → ℤ
  p : ℕ

namespace Arena

variable (D : Arena N n e)

def val (u : Fin n → ℤ) : ℤ := D.c ⬝ᵥ (u ∘ D.π)

structure Work (R : Finset (Fin n)) (u : Fin n → ℤ) : Prop where
  ker : D.E *ᵥ u = 0
  on : On R u
  pos : ∀ i, 0 ≤ u (D.π i)

def Item (R : Finset (Fin n)) (x : Fin N → ℤ) : Prop :=
  ∃ u, D.Work R u ∧ Atom D.E u ∧ ¬ (D.p : ℤ) ∣ D.val u ∧ u ∘ D.π = x

def Quiet (R : Finset (Fin n)) : Prop := ∀ u, D.Work R u → D.val u = 0

def Cap (R : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → Fin n → ℤ), (∀ j, D.Work R (f j) ∧ D.val (f j) ≠ 0) →
    (∀ i, ∑ j, f j (D.π i) ≤ 1) → m ≤ k

def Seal (R B : Finset (Fin n)) : Prop :=
  Disjoint R B ∧ ∀ u, Atom D.E u → (∀ a ∈ B, u a = 0) → On R u ∨ On Rᶜ u

def Center (d C : ℕ) : Prop :=
  ∃ h : Fin n → ℝ, realMatrix D.E *ᵥ h = 0 ∧
    (∀ i, 1 / (d : ℝ) ≤ h (D.π i) ∧ h (D.π i) ≤ 1) ∧ ∀ a, |h a| ≤ (C : ℝ)

def Balanced (σ : Fin 3 → Fin n) : Prop :=
  ∀ u : Fin n → ℤ, D.E *ᵥ u = 0 → u (σ 0) + u (σ 1) + u (σ 2) = 0

/-- Each cut has a left and right private region and an ordered boundary. -/
structure Gate where
  L : Finset (Fin n)
  R : Finset (Fin n)
  σ : Fin 3 → Fin n
  apart : Disjoint L R
  left : ∀ i, σ i ∉ L
  right : ∀ i, σ i ∉ R
  balance : D.Balanced σ
  split : ∀ u : Fin n → ℤ, D.E *ᵥ u = 0 → u ∘ σ = 0 →
    ∃ v w, D.E *ᵥ v = 0 ∧ D.E *ᵥ w = 0 ∧ On L v ∧ On R w ∧ v + w = u

def Through (R : Finset (Fin n)) (σ : Fin 3 → Fin n) (t : Transfer)
    (x : Fin N → ℤ) : Prop :=
  ∃ u, D.Work R u ∧ Atom D.E u ∧ ¬ (D.p : ℤ) ∣ D.val u ∧ u ∘ D.π = x ∧ u ∘ σ = t

def Single (cuts : Set D.Gate) (R : Finset (Fin n)) : Prop :=
  ∀ g ∈ cuts, D.Quiet (R ∩ g.L) ∨ D.Quiet (R ∩ g.R)

end Arena

/-- Large weight with one common nonzero trace yields many
disjoint solutions with the opposite trace inside the same region.
The value of each of them is zero. -/
def OppositeSupply : Prop :=
  ∀ {N n e d C k : ℕ} (D : Arena N n e) (R B : Finset (Fin n)),
    0 < d → D.Center d C → D.Seal R B → D.Cap R k →
    ∀ (σ : Fin 3 → Fin n) (t : Transfer), D.Balanced σ → Root t →
    ∀ {I : Type} [Fintype I] (f : I → Fin n → ℤ) (w : I → ℝ),
      (∀ i, D.Work R (f i)) → (∀ i, f i ∘ σ = t) → (∀ i, 0 ≤ w i) →
      (∀ a, ∑ i, w i * (f i (D.π a) : ℝ) ≤ 1) →
      ∃ (m : ℕ) (g : Fin m → Fin n → ℤ),
        (∀ i, D.Work R (g i) ∧ Atom D.E (g i) ∧ g i ∘ σ = -t ∧ D.val (g i) = 0) ∧
        (∀ a, ∑ i, g i (D.π a) ≤ 1) ∧
        (∑ i, w i) ≤ (d : ℝ) * (((B.card : ℝ) + 2) * (C + 1) + k + m)

/-- A bound for one trace, using the two private packing bounds. -/
def CrossingBound : Prop :=
  ∀ {N n e d C k b : ℕ} (D : Arena N n e) (R B : Finset (Fin n)),
    0 < d → D.Center d C → D.Seal R B → D.Cap R k →
    ∀ (g : D.Gate) (t : Transfer), Root t →
      Packed (D.Item (R ∩ g.L)) b → Packed (D.Item (R ∩ g.R)) b →
      Packed (D.Through R g.σ t) (d * ((B.card + 2) * (C + 1) + k + 4*b))

/-- An estimate for regions with a quiet side at every cut suffices.
Each descent may add three boundary coordinates. -/
def Localization : Prop :=
  ∀ d C k s b : ℕ, 0 < d → ∃ a : ℕ,
    ∀ {N n e : ℕ} (D : Arena N n e) (cuts : Set D.Gate), D.Center d C →
    (∀ R B, D.Seal R B → B.card ≤ s + 3*k → D.Cap R k → D.Single cuts R →
      Packed (D.Item R) b) →
    ∀ R B, D.Seal R B → B.card ≤ s → D.Cap R k → Packed (D.Item R) a

end GroupOptimization.GeneralDeltaIP.Packing
