import GeneralDeltaChallenges.PriceLP
import GeneralDeltaChallenges.BasePricing
import GeneralDeltaChallenges.BitPrograms
import Challenges.GroupConstrainedIP.GainGraphs

/-! # Charging every nonzero closed walk or surviving bounded vertex deletion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tolls

open GroupSFM GroupSFM.Machine GroupConstrainedIP Gain GainGraphs
open scoped Classical

variable {n e : ℕ} (tail head : Fin e → Fin n) (L : Labelling.{0} e)
    (w : Fin e → ℤ) (a : ℤ)

def network : GainMultidigraph (Fin n) (Fin e) L.G := ⟨⟨tail,head⟩,L.γ⟩

def Charges (B : ℕ) (y : Price n) : Prop :=
  (∀ v, 0 ≤ y.num v) ∧ (∑ v, y.num v) ≤ B * y.den ∧
    ∀ W : Walk (network tail head L), W.finish = W.start → W.gain ≠ 0 →
      a * y.den ≤ (W.arcs.map fun j ↦ w j * y.den + a * y.num (head j)).sum

def Robust (F c : ℕ) : Prop :=
  ∃ S : Finset (Fin e), (∑ j ∈ S, w j) ≤ F * a ∧
    ∀ X : Finset (Fin n), X.card ≤ c →
      ∃ C : SimpleCycle (network tail head L),
        C.gain ≠ 0 ∧ Disjoint C.verts X ∧ ∀ j ∈ C.arcs, j ∈ S

def FlowToll : Prop :=
  ∀ h c : ℕ, ∃ F B : ℕ, 0 < F ∧ 0 < B ∧
  ∀ {Ω : Type} {src : Ω → Value} {n e : Ω → ℕ}
    {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
    {w : ∀ i, Fin (e i) → ℤ} {a : Ω → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ .idx (n i)) →
    BitData src (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val) →
    BitData src (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val) →
    BitData src (fun i ↦ (L i).input) →
    BitData src (fun i ↦ .integerVector (w i)) →
    BitData src (fun i ↦ .rat (a i)) →
    (∀ i, (L i).m ≤ h) → (∀ i j, 0 ≤ w i j) → (∀ i, 0 < a i) →
    ∃ (tag : Ω → Bool) (y : ∀ i, Price (n i)),
      BitData src (fun i ↦ .pair (.bit (tag i)) (y i).encode) ∧
      ∀ i, (tag i = true → Charges (tail i) (head i) (L i) (w i) (a i) B (y i)) ∧
        (tag i = false → Robust (tail i) (head i) (L i) (w i) (a i) F c)

end GroupOptimization.GeneralDeltaIP.Flow.Tolls
