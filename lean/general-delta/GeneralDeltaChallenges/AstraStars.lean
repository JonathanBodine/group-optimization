import GeneralDeltaChallenges.ActualProgram
import GeneralDeltaChallenges.AstraDefect

/-! # Theorem 10.9. A uniform linear signed lift

Edge-by-vertex matrices Y use Actual's convention. The returned data
contains the retained vertex labels and the transpose of Y. Solution
contains signed incidence, rooting, all equations, distance, cap and the
packing bound for disjoint unbalanced vertex sets.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision Actual
open scoped Classical


variable {N m p r b : ℕ}

def beta (L : Submodule ℚ (Fin N → ℚ)) (a z : Fin N → Fin m) :=
  distance (modTwo L) (tension (ZMod 2) a z) + Nat.log 2 (rho L)

def accepts (c d : ℕ) (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → Fractions N) (out : Value) :=
  let K := c * (d+1) * beta (Cap.rowSpace H) a z
  ∃ (p : ℕ) (s : Fin p → Fin m) (Y : Matrix (Fin N) (Fin p) ℤ),
    out = result s Y ∧ Injective s ∧ Exact a z s Y ∧
    Solution (Cap.rowSpace H) (listed B) Y K K

def UniformLift : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∃ (q : ICode) (f g : ℕ),
    ∀ {N m r b d : ℕ} (H : Matrix (Fin r) (Fin N) ℤ)
      (a z : Fin N → Fin m) (B : Fin b → Fractions N),
      LinearIndependent ℚ (overQ H).row → allowed d H a z B →
      Runs q f g (N + m + r + b) (problem H a z B) (accepts c d H a z B)

def FamilyLift : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ {Ω : Type} {E : Env Ω} {N m r b d : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {B : ∀ i, Fin (b i) → Fractions (N i)},
    SP E (fun i ↦ problem (H i) (a i) (z i) (B i)) →
    (∀ i, LinearIndependent ℚ (overQ (H i)).row) →
    (∀ i, allowed (d i) (H i) (a i) (z i) (B i)) →
    ∃ (p : Ω → ℕ) (s : ∀ i, Fin (p i) → Fin (m i))
      (Y : ∀ i, Matrix (Fin (N i)) (Fin (p i)) ℤ),
      SP E (fun i ↦ result (s i) (Y i)) ∧
      ∀ i, let K := c * (d i + 1) * beta (Cap.rowSpace (H i)) (a i) (z i)
           Injective (s i) ∧ Exact (a i) (z i) (s i) (Y i) ∧
             Solution (Cap.rowSpace (H i)) (listed (B i)) (Y i) K K

def Necessity : Prop :=
  ∀ n : ℕ, ∀ l : Bool, ∃ (N m : ℕ) (H : Matrix (Fin n) (Fin N) ℤ) (a z : Fin N → Fin m),
    LinearIndependent ℚ (overQ H).row ∧
    beta (Cap.rowSpace H) a z = n ∧
    (if l then (∀ e, a e = z e) ∧ rho (Cap.rowSpace H) = 1
     else modTwo (Cap.rowSpace H) = tension (ZMod 2) a z ∧ rho (Cap.rowSpace H) = 2^n) ∧
    ∀ W : Submodule ℚ (Fin N → ℚ), (∀ x ∈ W, ∀ e, a e = z e → x e = 0) →
      n ≤ distance (Cap.rowSpace H) W

def SignedLift : Prop := UniformLift ∧ Necessity

end GroupOptimization.GeneralDeltaIP.Astra.Stars
