import GeneralDeltaIP.FlowTables.Menu
import GeneralDeltaIP.FlowTables.Packing
import GeneralDeltaIP.FlowPrivate.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open FlowPrivate Terminals ResiduePatterns
open scoped Classical

namespace Wire


open Gain Terrain.Sorted.Exc

variable {J : Base} {t : ℕ}

abbrev cap (n : ℕ) := n * (3 * (2*n))

abbrev bids (n : ℕ) := Terrain.Sorted.Exc.side (cap n)

structure Model (J : Base) (t : ℕ) where
  A : Fin J.n → Terminals.Path (t+1)
  T : Fin J.n → Menu J.L.G
  d : Fin t → ℤ
  N : Fin J.n → ℕ
  π : ∀ i, Fin (N i) → Fin J.n
  x : ∀ i, Fin (T i).size → Fin (N i) → ℤ

namespace Model

variable (U : Model J t)

def request (j : Fin (bids J.n)) : Fin (t+1) → ℤ :=
  Fin.cons (Terrain.Sorted.Exc.coord (cap J.n) j) U.d

def word (y : Tables.Pick U.T) (j : Fin J.n) : ℤ :=
  ∑ i, ∑ k, if U.π i k = j then U.x i (y i) k else 0

def input : Value :=
  .pair (.integerVector U.d) (.pair (Tables.paths U.A)
    (.pair (.vec J.n (fun i ↦ .vec (U.N i) fun j ↦ .idx (U.π i j).val))
      (.vec J.n fun i ↦ (U.T i).output J.L.e (U.x i))))

def ready : Prop := ∀ i, 0 < (U.T i).size

structure Sound (I : Gain.Box J.n) (c : Fin J.n → ℤ) (q : ℕ) : Prop where
  valid : U.ready → Tables.Valid U.A U.T (q+1)
  cover : ∀ z, J.feasible I z → ∃ (j : Fin (bids J.n)) (y : Tables.Pick U.T),
    Tables.total U.A U.T y = U.request j ∧ Tables.mark U.T y = J.L.r ∧
      Tables.cost U.T y ≤ c ⬝ᵥ z
  realize : (∃ z, J.T *ᵥ z = J.f) → ∀ j y, Tables.total U.A U.T y = U.request j →
    Tables.mark U.T y = J.L.r → J.feasible I (U.word y) ∧ c ⬝ᵥ U.word y = Tables.cost U.T y

theorem demand (b : ∀ i j k, |(U.T i).q j k| ≤ (2:ℤ)*J.n)
    (y : Tables.Pick U.T) (real : ∀ v : Fin t, Tables.total U.A U.T y v.succ = U.d v) :
    ∃ j, Tables.total U.A U.T y = U.request j := by
  let w := Tables.total U.A U.T y
  have small : |w 0| ≤ (cap J.n : ℤ) := by
    unfold w Tables.total Tables.emit
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin J.n, (3:ℤ)*(2*J.n) := by
        refine sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _ : Fin 3, (2:ℤ)*J.n := by
            refine sum_le_sum fun k _ ↦ ?_
            have e : |Terminals.pin (U.A i k) 0| ≤ 1 := by
              cases U.A i k with
              | none => simp [Terminals.pin]
              | some l =>
                simp [Terminals.pin,Reading.unit,Stable.Box.act]
                split_ifs <;> simp
            rw [abs_mul]
            exact (mul_le_mul (b i _ _) e (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
          _ = _ := by simp
      _ = _ := by simp [cap]
  obtain ⟨a,h⟩ := abs_le.mp small
  refine ⟨⟨(w 0 + cap J.n).toNat,by unfold bids Terrain.Sorted.Exc.side; omega⟩,?_⟩
  funext k
  cases k using Fin.cases with
  | zero =>
    change w 0 = (↑(w 0 + cap J.n).toNat : ℤ) - cap J.n
    omega
  | succ k => exact real k

end Model

end Wire
end GroupOptimization.GeneralDeltaIP.Flow
