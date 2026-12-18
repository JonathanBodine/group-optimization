import GroupOptimization.Minimization.Exchange
import GroupOptimization.Minimization.GreedyPrograms

/-!
# The exchange contributes only a fresh polynomial denominator

These estimates depend on the lengths of the greedy coordinates used in the exchange,
with no dependence on the current convex weights or on a global oracle bound.
-/

namespace GroupOptimization.GroupSFM.Schrijver

open Machine SchrijverSFM RationalTape
open scoped Classical

def exchangeSize (n g : ℕ) :=
  let K := linearSize n (greedySize g + 3) + 2
  2 * (n * K) + K + 6

theorem growth_exchange {Ω : Type*} {E : Env Ω} {a b : Ω → ℕ → ℕ}
    (ha : Growth E a) (hb : Growth E b) :
    Growth E (fun u B ↦ exchangeSize (a u B) (b u B)) := by
  have hk := (growth_linear ha ((growth_greedy hb).add (.const 3))).add (.const 2)
  exact (((Growth.const 2).mul (ha.mul hk)).add hk).add (.const 6)

variable {n g : ℕ} {o : Order n} {s t : Fin n} {f : ValueFunction n}

theorem exchange_size (hs : Submodular f) (hst : o s < o t)
    (ho : ∀ u, ratSize (greedy f o u) ≤ g)
    (hm : ∀ v u, ratSize (greedy f (move o s v) u) ≤ g) :
    let e := exchange hs o s t
    ratSize e.delta⁻¹ ≤ exchangeSize n g ∧ ∀ v, ratSize (e.share v) ≤ exchangeSize n g := by
  dsimp only [exchange, exchangeSize]
  split
  · simp only [inv_zero, ratSize_zero]
    constructor
    · omega
    · intro w; split <;> simp
  · rename_i h
    have hc (v u) : ratSize (changes f o s v u) ≤ greedySize g :=
      (ratSize_sub ..).trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.add_le_add (hm v u) (ho u)) 1))
    have hk := (coefficients_system hs h).size hc
    have hb := size_sum _ (Fintype.card_fin n).le hk
    have hd := ratSize_div 1 _ (coefficients_pos hs hst h).ne'
    rw [one_div, ratSize_one] at hd
    dsimp only
    rw [inv_inv]
    constructor
    · omega
    · intro v
      exact (ratSize_mul ..).trans (by have := hk v; omega)

end GroupOptimization.GroupSFM.Schrijver
