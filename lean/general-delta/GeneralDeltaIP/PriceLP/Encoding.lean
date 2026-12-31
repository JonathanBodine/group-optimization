import GeneralDeltaChallenges.PriceLP
import TrimodularIP.Program

/-! # Conversion between Paper II fractions and prices

The right side enters with unit denominators. The price leaves with
the product of all denominators, including the empty product.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.PriceLP

open Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program

variable {n : ℕ}

def rhs (b : Vec ℤ n) : Fractions n :=
  ⟨b, fun _ => 1, fun _ => Nat.one_pos⟩

theorem rhs_val (b : Vec ℤ n) : (rhs b).val = intVec ℚ b := by
  funext i
  simp [rhs, Fractions.val, intVec]

def price (v : Fractions n) : Price n :=
  ⟨factor v, clearVec v, by exact_mod_cast positive v⟩

theorem price_val (v : Fractions n) : (price v).val = v.val := by
  funext i
  have h : (clearVec v i : ℚ) = (factor v : ℚ) * v.val i := congrFun (cleared v) i
  simp only [Price.val, price, Int.cast_natCast, h]
  exact mul_div_cancel_left₀ _ (posQ v).ne'

variable {Ω : Type} {E : Env Ω} {r : Ω → ℕ}

theorem rhsAct {b : ∀ i, Vec ℤ (r i)}
    (u : Act E (fun _ => Seed.seed true)) (hb : Act E (fun i => .integerVector (b i))) :
    Act E (fun i => .fractions (rhs (b i))) := by
  refine mapAct u hb fun D h => ?_
  have ones : SP D (fun i => .rats (fun _ : Fin (r i) => (↑(1 : ℕ) : ℚ))) :=
    h.len.vector fun F _ _ => (Run.oneQ F).congr fun _ => by simp
  exact h.both ones

theorem priceAct {v : ∀ i, Fractions (r i)}
    (u : Act E (fun _ => Seed.seed true)) (hv : Act E (fun i => .fractions (v i))) :
    Act E (fun i => (price (v i)).encode) := by
  refine mapAct u hv fun _ h => ?_
  refine ((factors h).both (clearProgram h)).congr fun i => ?_
  simp [price, Price.encode]

theorem zeroAct (u : Act E (fun _ => Seed.seed true))
    (hr : Act E (fun i => .idx (r i))) :
    Act E (fun i => (Price.mk 1 (0 : Vec ℤ (r i)) (by decide)).encode) := by
  refine mapAct u hr fun D h => ?_
  exact ((Run.oneQ D).both (zeroProgram h)).congr fun _ => by simp [Price.encode]

end GroupOptimization.GeneralDeltaIP.Gain.PriceLP
