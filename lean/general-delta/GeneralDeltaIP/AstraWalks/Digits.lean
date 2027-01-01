import GeneralDeltaChallenges.AstraWalksImprove

/-! # A counting bound on well separated prices of binary vectors -/

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix Flow.Cone

variable {B k m : ℕ}

private def value (g : ℕ → ℤ) (d : Fin k → Fin B) :=
  ∑ i, (d i).val * g i.val

private theorem value_cons (g : ℕ → ℤ) (d : Fin (k+1) → Fin B) :
    value g d = (d 0).val * g 0 + value (fun i ↦ g (i+1)) (fun i : Fin k ↦ d i.succ) := by
  unfold value
  rw [Fin.sum_univ_succ]
  rfl

private theorem value_lt (g : ℕ → ℤ) (d : Fin k → Fin B) (x : ℤ) (hx : 0 < x)
    (pos : ∀ i, i < k → 0 < g i)
    (init : 0 < k → B * g 0 ≤ x) (dec : ∀ i, i+1 < k → B * g (i+1) ≤ g i) :
    value g d < x := by
  induction k generalizing x g with
  | zero => simpa [value] using hx
  | succ k ih =>
    rw [value_cons]
    have g0 := pos 0 (by omega)
    have b := ih (fun i ↦ g (i+1)) (fun i : Fin k ↦ d i.succ) (g 0) g0
      (fun i h ↦ pos (i+1) (by omega)) (fun h ↦ dec 0 (by omega))
      (fun i h ↦ dec (i+1) (by omega))
    have le := mul_le_mul_of_nonneg_right (show ((d 0).val : ℤ) + 1 ≤ B by omega) g0.le
    linarith [init (by omega)]

private theorem unique_value (g : ℕ → ℤ) (pos : ∀ i, i < k → 0 < g i)
    (dec : ∀ i, i+1 < k → B * g (i+1) ≤ g i) :
    Function.Injective (value (B := B) (k := k) g) := by
  induction k generalizing g with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim ..
  | succ k ih =>
    intro a b eq
    let r := fun i ↦ g (i+1)
    let tail (a : Fin (k+1) → Fin B) (i : Fin k) := a i.succ
    have hp (i) (hi : i < k) : 0 < r i := pos (i+1) (by omega)
    have hd (i) (hi : i+1 < k) : B * r (i+1) ≤ r i := dec (i+1) (by omega)
    have g0 := pos 0 (by omega)
    have bounds (d : Fin (k+1) → Fin B) :
        (d 0).val * g 0 ≤ value g d ∧ value g d < ((d 0).val + (1 : ℤ)) * g 0 := by
      rw [value_cons,add_mul,one_mul]
      refine ⟨le_add_of_nonneg_right (sum_nonneg fun i _ ↦
        mul_nonneg (Int.natCast_nonneg _) (hp i i.isLt).le),?_⟩
      exact add_lt_add_right (value_lt r (tail d) _ g0 hp (fun h ↦ dec 0 (by omega)) hd) _
    have cmp (u v : Fin (k+1) → Fin B) (h : value g u = value g v) : u 0 ≤ v 0 := by
      by_contra! bad
      have b := mul_le_mul_of_nonneg_right
        (show ((v 0).val : ℤ) + 1 ≤ (u 0).val by omega) g0.le
      linarith [(bounds u).1,(bounds v).2]
    have head := le_antisymm (cmp a b eq) (cmp b a eq.symm)
    rw [value_cons,value_cons g b,head] at eq
    have t : tail a = tail b := ih r hp hd (add_left_cancel eq)
    funext i
    exact Fin.cases head (fun j ↦ congrFun t j) i

private theorem radix (h : 2 ≤ m) : (m+1)^m < 2^(m^2) := by
  have grow : m+1 < 2^m := by
    induction m, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  rw [sq,pow_mul]
  exact Nat.pow_lt_pow_left grow (by omega)

theorem fewScales (h : 2 ≤ m) (v : Fin (m+1) → Fin m → ℤ) (c : Fin m → ℤ)
    (hv : ∀ i, bits (v i)) (g : ℕ → ℤ)
    (eq : ∀ i : Fin (m+1), g i.val = c ⬝ᵥ v i)
    (pos : ∀ i, i < m+1 → 0 < g i)
    (dec : ∀ i, i+1 < m+1 → (2 : ℤ)^(m^2) * g (i+1) ≤ g i) : False := by
  let B := 2^(m^2)
  let E := (m+1)*B
  let sumAt (d : Fin (m+1) → Fin B) (j : Fin m) := ∑ i, (d i).val * v i j
  have bound (d : Fin (m+1) → Fin B) (j) : 0 ≤ sumAt d j ∧ sumAt d j < (E : ℤ) := by
    constructor
    · exact sum_nonneg fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) (by rcases hv i j with l|l <;> simp [l])
    calc
      _ < ∑ _i : Fin (m+1), (B : ℤ) := by
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro i _
        have := (d i).isLt
        rcases hv i j with l|l <;> rw [l] <;> simp; omega
      _ = _ := by simp [E]
  let code (d : Fin (m+1) → Fin B) (j : Fin m) : Fin E :=
    ⟨(sumAt d j).toNat,by have := bound d j; omega⟩
  have key (d : Fin (m+1) → Fin B) : value g d = c ⬝ᵥ sumAt d := by
    simp only [value,eq,dotProduct,sumAt,mul_sum,mul_left_comm (c _)]
    rw [sum_comm]
  have inj : Function.Injective code := by
    intro a b same
    have s : sumAt a = sumAt b := by
      ext j
      have l : (sumAt a j).toNat = (sumAt b j).toNat := congrArg Fin.val (congrFun same j)
      have := (bound a j).1
      have := (bound b j).1
      omega
    apply unique_value g pos (B := B) (by simpa [B] using dec)
    rw [key,key,s]
  have impossible := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun,Fintype.card_fin,E,mul_pow,pow_succ B m] at impossible
  have b : 0 < B^m := by unfold B; positivity
  exact (radix h).not_ge (le_of_mul_le_mul_right (by rwa [mul_comm (B^m)] at impossible) b)

end GroupOptimization.GeneralDeltaIP.AstraWalks
