import GeneralDeltaChallenges.FlowTables

/-! # Fixed finite group pricing of transfer tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

def FixedPrice (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G) : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ} {target : Ω → G}
    {A : ∀ i, Fin (s i) → Path (n i)} {T : ∀ i, Fin (s i) → Menu G}
    {d : ∀ i, Fin (n i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ .groupIndex e (target i)) → BitData src (fun i ↦ paths (A i)) →
    BitData src (fun i ↦ menus (T i) e) → BitData src (fun i ↦ .integerVector (d i)) →
    (∀ i, Valid (A i) (T i) r) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (T i)),
      BitData src (fun i ↦ output (T i) (yes i) (x i)) ∧
      ∀ i, answer (A i) (T i) (d i) (target i) (yes i) (x i)

def FromFixed : Prop :=
  (∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G), FixedPrice r e) →
    TablePricing

variable {s : ℕ} {G : Type} [AddCommGroup G] (T : Fin s → Menu G)

abbrev Limits := ∀ j, Finset (Fin (T j).size)

def masks (M : Limits T) : Value := .vec s fun j ↦ .mask (M j)

def markAnswer (M : Limits T) (a : G) (yes : Prop) (x : Pick T) :=
  (yes → (∀ j, x j ∈ M j) ∧ mark T x = a) ∧
    ∀ y, (∀ j, y j ∈ M j) → mark T y = a → yes ∧ cost T x ≤ cost T y

def MarkPrice : Prop :=
  ∀ {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G)
    {Ω : Type} {src : Ω → Value} {s : Ω → ℕ} {target : Ω → G}
    {T : ∀ i, Fin (s i) → Menu G} {M : ∀ i, Limits (T i)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ .groupIndex e (target i)) →
    BitData src (fun i ↦ menus (T i) e) → BitData src (fun i ↦ masks (T i) (M i)) →
    (∀ i j, 0 < (T i j).size) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (T i)),
      BitData src (fun i ↦ output (T i) (yes i) (x i)) ∧
      ∀ i, markAnswer (T i) (M i) (target i) (yes i) (x i)

end GroupOptimization.GeneralDeltaIP.Flow.Tables
