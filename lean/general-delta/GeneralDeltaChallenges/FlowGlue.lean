import GeneralDeltaChallenges.FlowTables

/-! # Uncolored optimization and scalar prices for signed tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix GroupSFM GroupSFM.Machine FlowPrivate Terminals ResiduePatterns
open scoped Classical

variable {n s : ℕ} {G : Type} [AddCommGroup G]
    (A : Fin s → Path n) (T : Fin s → Menu G)

def touches (x y : Pick T) (S : Finset (Fin n)) (i : Fin s) :=
  ∃ k v a, A i k = some (v,a) ∧ v ∈ S ∧ (T i).q (y i) k ≠ (T i).q (x i) k

def splitTables (x y : Pick T) (S : Finset (Fin n)) :=
  univ.filter fun i ↦ touches A T x y S i ∧ touches A T x y Sᶜ i

structure Quote (n s : ℕ) where
  scale : ℤ
  price : Fin n → ℤ
  R : ℤ
  loss : Fin s → ℤ
  count : ℕ
  active : Fin count → Prop
  shore : Fin count → Finset (Fin n)

def Quote.encode (q : Quote n s) : Value :=
  .pair (.pair (.rat q.scale) (.integerVector q.price))
    (.pair (.pair (.rat q.R) (.integerVector q.loss))
      (.vec q.count fun i ↦ .pair (.bit (decide (q.active i))) (.mask (q.shore i))))

structure Quoted (d : Fin n → ℤ) (x : Pick T) (q : Quote n s) : Prop where
  feasible : total A T x = d
  best : ∀ y, total A T y = d → cost T x ≤ cost T y
  pos : 0 < q.scale
  nonneg : ∀ i, 0 ≤ q.loss i
  budget : ∑ i, q.loss i = q.R
  bound : ∀ i j, -q.loss i ≤ q.scale * ((T i).c j - (T i).c (x i)) -
    q.price ⬝ᵥ emit (A i) ((T i).q j - (T i).q (x i))
  hard : ∀ i, q.active i → ¬balance A (q.shore i) ∧ ¬balance A (q.shore i)ᶜ
  cover : ∀ y, total A T y = d → q.scale * (cost T y - cost T x) < 2*q.R →
    ∃ i, q.active i ∧ (splitTables A T x y (q.shore i)).card ≤ 2

def FlowGlue : Prop :=
  ∀ r g : ℕ, ∀ {Ω : Type} {src : Ω → Value} {n s p : Ω → ℕ} {L : ∀ i, Labelling.{0} (p i)}
    {A : ∀ i, Fin (s i) → Path (n i)} {T : ∀ i, Fin (s i) → Menu (L i).G}
    {d : ∀ i, Fin (n i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (L i).input) → BitData src (fun i ↦ paths (A i)) →
    BitData src (fun i ↦ menus (T i) (L i).e) →
    BitData src (fun i ↦ .integerVector (d i)) →
    (∀ i, (L i).m ≤ g) → (∀ i, Valid (A i) (T i) r) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Pick (T i)) (q : ∀ i, Quote (n i) (s i)),
      BitData src (fun i ↦ .pair (output (T i) (yes i) (x i)) (q i).encode) ∧
      ∀ i, (yes i → Quoted (A i) (T i) (d i) (x i) (q i)) ∧
        (∀ y, total (A i) (T i) y = d i → yes i)

end GroupOptimization.GeneralDeltaIP.Flow.Tables
