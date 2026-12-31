import GeneralDeltaChallenges.WordSplit

/-! # Simultaneous fractional-part approximation

For at most K coordinates there are at most P^K patterns of fractional
parts binned at precision 1/P. A repeated pattern supplies a positive
multiplier bounded independently of the entries.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.WordApprox

variable {P K : ℕ}

private def bin (hp : 0 < P) (x : ℝ) : Fin P :=
  ⟨⌊Int.fract x * P⌋₊,by
    have pos : (0 : ℝ) < P := by exact_mod_cast hp
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) pos.le)]
    exact mul_lt_of_lt_one_left pos (Int.fract_lt_one _)⟩

private theorem near {hp : 0 < P} {x y : ℝ} (he : bin hp x = bin hp y) :
    |Int.fract y - Int.fract x| < 1 / (P : ℝ) := by
  have pos : (0 : ℝ) < P := by exact_mod_cast hp
  have eq : ⌊Int.fract x * P⌋₊ = ⌊Int.fract y * P⌋₊ := congrArg Fin.val he
  have hx := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) pos.le)
  have hy := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) pos.le)
  have ux := Nat.lt_floor_add_one (Int.fract x * P)
  have uy := Nat.lt_floor_add_one (Int.fract y * P)
  rw [eq] at hx ux
  rw [lt_div_iff₀ pos, ← abs_of_pos pos, ← abs_mul, sub_mul, abs_lt]
  constructor <;> linarith

theorem simultaneous {ι : Type} [Fintype ι] (hk : Fintype.card ι ≤ K)
    (hp : 0 < P) (x : ι → ℝ) :
    ∃ (j : ℕ) (z : ι → ℤ), 0 < j ∧ j ≤ P^K ∧
      ∀ i, |(j : ℝ) * x i - z i| < 1 / (P : ℝ) := by
  classical
  let pattern := fun t : Fin (P^K + 1) ↦ fun i ↦ bin hp ((t.val : ℝ) * x i)
  have hc : Fintype.card (ι → Fin P) < Fintype.card (Fin (P^K + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right hp hk)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt pattern hc
  obtain ⟨s,t,hst,eq⟩ : ∃ s t, s < t ∧ pattern s = pattern t := by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,b,h,he⟩
    exact ⟨b,a,h,he.symm⟩
  have h : s.val < t.val := hst
  refine ⟨t.val - s.val, fun i ↦ ⌊(t.val : ℝ) * x i⌋ - ⌊(s.val : ℝ) * x i⌋,
    by omega,by omega,fun i ↦ ?_⟩
  have close := near (congrFun eq i)
  rw [Nat.cast_sub h.le, Int.cast_sub, sub_mul, sub_sub_sub_comm]
  exact close

end GroupOptimization.GeneralDeltaIP.Gain.WordApprox
