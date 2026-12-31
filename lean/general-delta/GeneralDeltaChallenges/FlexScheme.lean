import GeneralDeltaChallenges.KeepGain
import GeneralDeltaChallenges.GainInterior

/-! # Recursive elimination of local obstructions to integral rounding -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}
variable {t b c q : ℕ}

def positions (e : Fin n → Fin N) (F : Finset (Fin N)) :=
  univ.filter fun i ↦ e i ∈ F

def Options (U : Matrix (Fin k) (Fin n) ℤ) (F : Finset (Fin n))
    (t b : ℕ) (δ H : ℝ) : Prop :=
  ∃ S A : Fin t → Finset (Fin n), Overlap A b ∧
    (∀ i, Modify U F (S i) (A i) δ H) ∧
    ∀ i y, On (S i) y → Roundable U y

/-- After any further pins there are many locally supported corrections,
or a bounded number of pins permits one fewer exceptional step. -/
def Scheme (U : Matrix (Fin k) (Fin n) ℤ) (t b c : ℕ) (δ H : ℝ) :
    ℕ → Finset (Fin n) → Prop
  | 0, F => ∀ S ⊆ F, Options U S t b δ H
  | q+1, F => ∀ S ⊆ F, Options U S t b δ H ∨
    ∃ Z : Finset (Fin n), Z.card ≤ c ∧ Scheme U t b c δ H q (S \ Z)

def GlobalOptions : Prop :=
  ∀ {N n h k t b : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (U : Matrix (Fin k) (Fin n) ℤ) (e : Fin n → Fin N)
    (F : Finset (Fin N)) (δ H : ℝ),
    Component T U e → 0 < δ → 1 ≤ H → Options U (positions e F) t b δ H →
    ∃ S A : Fin t → Finset (Fin N), Overlap A b ∧
      (∀ i, Modify T F (S i) (A i) δ H) ∧
      ∀ i y, On (S i) y → Roundable U (y ∘ e)

def HasScheme (P : Gain.Family) (q d : ℕ) :=
  ∃ (H : ℝ) (b : ℕ), 1 ≤ H ∧ ∀ t, ∃ c : ℕ,
    ∀ {n k : ℕ} (U : Matrix (Fin k) (Fin n) ℤ), Fits P U →
      Scheme U t b c (margin d) H q univ

def SchemeFlex : Prop :=
  ∀ P q a d, HasScheme P q d → Flexible P a d

end GroupOptimization.GeneralDeltaIP.Terrain
