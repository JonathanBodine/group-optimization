import GeneralDeltaChallenges.Paper7Rounding
import GeneralDeltaChallenges.HeightTests
import GeneralDeltaChallenges.Spectral

/-! # Lemma 7.8, TU section selection on signed potential copies

A `Terminals.Frame` partitions physical columns into private blocks. A
native column can be treated as a singleton block with no private row.
The export, independence and packing conditions suffice here, so neither
an arity bound nor a bound on the rank of the exported space is imposed.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Terrain Finset Matrix

/-- The conditions on the coherent row-space factor used in this lemma.
Packing counts disjoint vertex sets that cannot be simultaneously switched
to ordinary differences within the set. -/
structure Coherent {n : ℕ} (F : Terminals.Frame n) (q : ℕ) : Prop where
  partition : Shore.Partition F.S
  privateRows : ∀ i, ∃ b, ∀ j ∉ F.S b, F.M i j = 0
  tu : F.M.IsTotallyUnimodular
  independent : LinearIndependent ℚ ((overQ F.P).fromRows (overQ F.M)).row
  exports : ∀ i z, Circuits.Circuit (Circuits.null F.M) z → (∀ j ∉ F.S i, z j = 0) →
    ∃ x ∈ F.terminals i, ∃ y ∈ F.terminals i, F.P *ᵥ z = x - y
  bound : F.packing q

def sectionHeight (c : ℕ) := 3*c + 2

def sectionRadius (d c : ℕ) := 2 * sectionHeight c + 3 + 4*d*sectionHeight c

def sectionTrials (r d c q : ℕ) :=
  1 + 8*d*sectionHeight c*r*(8*q+1)*(2*sectionRadius d c+3)

def sectionFactor (r d c q : ℕ) :=
  8*sectionHeight c*(1 + 64*d*sectionHeight c*sectionTrials r d c q)^q

/-- The component interface permits any auxiliary factor on the other
coordinates. T presents the physical row space as a kernel. Consequently
`copied T π τ` presents its inverse image under the signed sum of copies.
Taking η equal to the maximum coordinate gives the stated norm bound.
The conclusion takes F to be the support of the new lift itself. -/
def SectionSelection : Prop :=
  ∀ r d c q : ℕ, 0 < d → 0 < c →
    ∀ {m n N h k : ℕ} (A : Terminals.Frame m), Coherent A q →
    ∀ T : Matrix (Fin k) (Fin m) ℤ, Cap.rowSpace T = Binary.dual A.space →
    ∀ (π : Fin n → Fin m) (τ : Fin n → ℤ), (∀ i, |τ i| = 1) →
    let V := copied T π τ
    ∀ J : Finset (Fin n), V *ᵥ (fun i => if i ∈ J then 1 else 0) = 0 → PackLimit V J c →
    ∀ σ : Fin n → ℤ, (∀ i, |σ i| = 1) →
    let U := signedCols V σ
    ∀ (B : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ) (e : Fin n → Fin N),
    Component B U e → MaxMinors (fromRows B W) d →
    ∀ (η : ℝ) (x : Fin N → ℝ) (p : Fin r → ℤ),
    0 ≤ η → η ≤ 1 / (sectionFactor r d c q : ℝ) → On J (x ∘ e) →
    Leveled B W p η x →
      ∃ y : Fin N → ℝ, Within y x ∧ Leveled B W p (sectionFactor r d c q * η) y ∧
        HasTUBasis (Binary.dual (Cap.rowSpace (restrictCols
          (positions e (univ.filter (fun j => y j ≠ 0))) U)))

end GroupOptimization.GeneralDeltaIP.Paper.S7
