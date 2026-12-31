import GeneralDeltaChallenges.Farm
import GeneralDeltaChallenges.BitPrograms

/-! # Optimization at one private site, with or without a fixed mark -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n k p : ℕ}

structure Site.Result (n : ℕ) where
  yes : Bool
  x : Fin n → ℤ

def Site.Result.input (r : Site.Result n) : Value :=
  .pair (.bit r.yes) (.integerVector r.x)

structure Site.Optimal (D : Site n k) (h : Fin 3 → ℤ)
    (P : (Fin n → ℤ) → Prop) (r : Site.Result n) : Prop where
  iff_exists : r.yes = true ↔ ∃ x, D.accepts h x ∧ P x
  accepts : r.yes = true → D.accepts h r.x
  mark : r.yes = true → P r.x
  best : ∀ x, D.accepts h x → P x → D.w ⬝ᵥ x ≤ D.w ⬝ᵥ r.x

def SiteOracle : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {g : ℕ} {n k p : Ω → ℕ}
    {D : ∀ i, Site (n i) (k i)} {h : Ω → Fin 3 → ℤ}
    {L : ∀ i, Labelling.{0} (p i)}
    {γ : ∀ i, Fin (n i) → (L i).G} {a : ∀ i, (L i).G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (D i).input) → BitData src (fun i ↦ .integerVector (h i)) →
    BitData src (fun i ↦ (L i).input) → BitData src (fun i ↦ .labels (L i).e (γ i)) →
    BitData src (fun i ↦ .groupIndex (L i).e (a i)) →
    (∀ i, (D i).Valid) → (∀ i, (L i).m ≤ g) →
    ∃ r : ∀ i, Site.Result (n i), BitData src (fun i ↦ (r i).input) ∧
      ∀ i, (D i).Optimal (h i) (fun x ↦ Gain.label (γ i) x = a i) (r i)

abbrev Site.Selector := ∀ {n k : ℕ}, Site n k → (Fin 3 → ℤ) → Site.Result n

/-- A single choice of an unmarked maximizer works in every family of queries. -/
def PlainSiteOracle : Prop :=
  ∃ select : Site.Selector,
    (∀ {n k : ℕ} (D : Site n k) (h : Fin 3 → ℤ), D.Valid →
      D.Optimal h (fun _ ↦ True) (select D h)) ∧
    ∀ {Ω : Type} {src : Ω → Value} {n k : Ω → ℕ}
      {D : ∀ i, Site (n i) (k i)} {h : Ω → Fin 3 → ℤ},
      BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
      BitData src (fun i ↦ (D i).input) → BitData src (fun i ↦ .integerVector (h i)) →
      (∀ i, (D i).Valid) → BitData src (fun i ↦ (select (D i) (h i)).input)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
