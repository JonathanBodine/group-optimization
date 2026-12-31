import GeneralDeltaChallenges.FlowPrivate
import GeneralDeltaChallenges.TrioPath
import GeneralDeltaChallenges.BaseFactors

/-! # Signed three-terminal tables with integral costs and group marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

variable {n s p g : ℕ} {G : Type} [AddCommGroup G]

namespace Tables

variable (A : Fin s → Path n) (T : Fin s → Menu G)

abbrev Pick := ∀ j, Fin (T j).size

def balance (S : Finset (Fin n)) :=
  ∃ c : Fin n → Bool, ∀ j k l v a w b,
    A j k = some (v,a) → A j l = some (w,b) → v ∈ S → w ∈ S →
    (c v == a) = (c w == b)

def pack (r : ℕ) :=
  ∀ {m : ℕ} (B : Fin m → Finset (Fin n)), Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    (∀ i, ¬ balance A (B i)) → m ≤ r

structure Valid (r : ℕ) : Prop where
  nonempty : ∀ j, 0 < (T j).size
  exchange : ∀ j, (T j).Exchange
  separate : ∀ j k l v a b, A j k = some (v,a) → A j l = some (v,b) → k = l
  missing : ∀ j k, A j k = none → ∀ i, (T j).q i k = 0
  packed : pack A r

def emit (P : Path n) (x : Triple) : Fin n → ℤ := ∑ k, x k • pin (P k)

def total (x : Pick T) : Fin n → ℤ := ∑ j, emit (A j) ((T j).q (x j))

def mark (x : Pick T) : G := ∑ j, (T j).h (x j)

def cost (x : Pick T) : ℤ := ∑ j, (T j).c (x j)

def answer (d : Fin n → ℤ) (a : G) (yes : Prop) (x : Pick T) :=
  (yes → total A T x = d ∧ mark T x = a) ∧
    ∀ y, total A T y = d → mark T y = a → yes ∧ cost T x ≤ cost T y

def paths : Value := .vec s fun j ↦ .integerMatrix (pathMatrix (A j))

def menus (e : Fin g ≃ G) : Value := .vec s fun j ↦ (T j).input e

def output (yes : Prop) (x : Pick T) : Value :=
  .pair (.bit (decide yes)) (.vec s fun j ↦ .idx (x j).val)

end Tables

def PriceAt (r g : ℕ) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n s p : Ω → ℕ} {L : ∀ i, Labelling.{0} (p i)}
    {A : ∀ i, Fin (s i) → Path (n i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {d : ∀ i, Fin (n i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (L i).input) → BitData src (fun i ↦ Tables.paths (A i)) →
    BitData src (fun i ↦ Tables.menus (T i) (L i).e) →
    BitData src (fun i ↦ .integerVector (d i)) →
    (∀ i, (L i).m ≤ g) → (∀ i, Tables.Valid (A i) (T i) r) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Tables.Pick (T i)),
      BitData src (fun i ↦ Tables.output (T i) (yes i) (x i)) ∧
      ∀ i, Tables.answer (A i) (T i) (d i) (L i).r (yes i) (x i)

def TablePricing : Prop := ∀ r g, PriceAt r g

def FromTables : Prop := TablePricing → Terminals.FlowPricing

end GroupOptimization.GeneralDeltaIP.Flow
