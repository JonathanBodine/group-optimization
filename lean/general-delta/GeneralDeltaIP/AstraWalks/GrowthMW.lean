import GeneralDeltaChallenges.AstraWalksTolls

/-! # Doubling cannot load a vertex three times the order

Apply Bernoulli's inequality to half a block twice. This avoids real
exponentials and suffices for the strict integer bound.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.MW

open Finset GainGraphs
open scoped Classical

variable {n e t B : ℕ} {G : Type} {D : GainMultidigraph (Fin n) (Fin e) G}

private theorem block {P : ℕ} (hp : 0 < P) :
    (1 + 1 / ((4*P : ℕ) : ℚ)) ^ (4*P) ≤ 4 := by
  let x := 1 / ((4*P : ℕ) : ℚ)
  have hx : 0 ≤ x := by unfold x; positivity
  have lower (i : ℕ) : (1 - i*x) * (1+x)^i ≤ 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,pow_succ,mul_comm ((1+x)^i),← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (show (1 - ((i:ℚ)+1)*x)*(1+x) ≤ 1-i*x by
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) i) (sq_nonneg x)])
        (by positivity)).trans ih
  have half := lower (2*P)
  have eq : ((2*P : ℕ) : ℚ)*x = 1/2 := by unfold x; push_cast; field_simp; ring
  rw [eq] at half
  have le : (1+x)^(2*P) ≤ 2 := by linarith
  change (1+x)^(4*P) ≤ 4
  rw [show 4*P = 2*P*2 by omega,pow_mul]
  nlinarith [show 0 ≤ (1+x)^(2*P) by positivity]

private theorem accumulated {u : ℕ → Fin n → ℚ} {C : Fin t → SimpleCycle D} (init : u 0 = 1)
    (step : ∀ i : Fin t, u (i.val+1) = doubleOn (u i) (C i).verts) (v : Fin n) :
    u t v = 2 ^ uses C v := by
  induction t with
  | zero => simp [init,uses]
  | succ t ih =>
    let F := fun i : Fin t ↦ C i.castSucc
    have eq := ih (C := F) fun i ↦ step i.castSucc
    have count : uses C v = uses F v + if v ∈ (C (Fin.last t)).verts then 1 else 0 := by
      simp only [uses,Finset.card_filter]
      rw [Fin.sum_univ_castSucc]
    have last := step (Fin.last t)
    simp only [Fin.val_last] at last
    rw [count,pow_add,last]
    simp only [doubleOn,eq]
    split <;> ring

private theorem total {u : ℕ → Fin n → ℚ} {C : Fin t → SimpleCycle D}
    (pos : 0 < B) (init : u 0 = 1)
    (step : ∀ i : Fin t, u (i.val+1) = doubleOn (u i) (C i).verts)
    (b : ∀ i : Fin t, B * ∑ x ∈ (C i).verts, u i x ≤ ∑ x, u i x) :
    (∑ x, u t x) ≤ n * (1 + 1 / (B : ℚ))^t := by
  induction t with
  | zero => simp [init]
  | succ t ih =>
    let F := fun i : Fin t ↦ C i.castSucc
    have le := ih (C := F) (fun i ↦ step i.castSucc) (fun i ↦ b i.castSucc)
    let S := (C (Fin.last t)).verts
    have pay : (∑ x ∈ S, u t x) ≤ (∑ x, u t x) / B :=
      (le_div_iff₀' (by positivity)).mpr (b (Fin.last t))
    have eq (x) : u (t+1) x = u t x + if x ∈ S then u t x else 0 := by
      have last := step (Fin.last t)
      simp only [Fin.val_last] at last
      rw [last]
      simp [doubleOn,S]
      split <;> simp
    simp_rw [eq,sum_add_distrib,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter,pow_succ,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right le (by positivity))
    rw [mul_add,mul_one,← mul_div_assoc,mul_one]
    exact add_le_add le_rfl pay

theorem frequency {u : ℕ → Fin n → ℚ} {C : Fin t → SimpleCycle D} {P : ℕ}
    (hp : 0 < P) (len : t = 4*P*n) (init : u 0 = 1)
    (step : ∀ i : Fin t, u (i.val+1) = doubleOn (u i) (C i).verts)
    (b : ∀ i : Fin t, ((4*P : ℕ) : ℚ) * ∑ x ∈ (C i).verts, u i x ≤ ∑ x, u i x)
    (v : Fin n) : uses C v < 3*n := by
  have a := total (B := 4*P) (by positivity) init step b
  have nn (x : Fin n) : 0 ≤ u t x := by rw [accumulated init step]; positivity
  have l := (single_le_sum (fun x _ ↦ nn x) (mem_univ v)).trans a
  rw [accumulated init step v] at l
  have lt : (n : ℚ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
  have high : (2:ℚ)^uses C v < (2:ℚ)^(3*n) := by
    refine lt_of_le_of_lt l ?_
    rw [len,pow_mul]
    calc
      _ ≤ (n:ℚ)*4^n := by gcongr; exact block hp
      _ < 2^n*4^n := mul_lt_mul_of_pos_right lt (by positivity)
      _ = (2:ℚ)^(3*n) := by rw [← mul_pow,pow_mul]; norm_num
  exact Nat.lt_of_not_ge fun h ↦ high.not_ge (pow_le_pow_right₀ (by norm_num) h)

end GroupOptimization.GeneralDeltaIP.AstraWalks.MW
