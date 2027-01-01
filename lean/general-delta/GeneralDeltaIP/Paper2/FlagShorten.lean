import GeneralDeltaIP.Paper2.FlagClasses

/-! # Short nonnegative representatives with individual upper bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

structure Counts (w : Fin r → ℤ) (b : ℕ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  mass : ∑ j, w j ≤ (b : ℤ)

variable {w : Fin r → ℤ} {a b : ℕ}

theorem Counts.mono (h : Counts w a) (le : a ≤ b) : Counts w b :=
  ⟨h.nonneg,h.mass.trans (by exact_mod_cast le)⟩

theorem Counts.entry (h : Counts w a) (j : Fin r) : w j ≤ (a : ℤ) :=
  (single_le_sum (f := w) (fun i _ ↦ h.nonneg i) (mem_univ j)).trans h.mass

theorem Counts.add_one (h : Counts w a) (j : Fin r) :
    Counts (Pi.single j 1 + w) (a+1) := by
  constructor
  · intro i
    simp only [Pi.add_apply,Pi.single_apply]
    split <;> have := h.nonneg i <;> omega
  · simp only [Pi.add_apply, sum_add_distrib, Pi.single_apply]
    simp
    have := h.mass
    omega

/-- Shortening preserves all upper bounds on the originally nonnegative
coordinates. In particular one may forbid any prescribed coordinates. -/
theorem compress {G : Type} [AddCommGroup G] [Finite G] (f : (Fin r → ℤ) →+ G)
    (z : Fin r → ℤ) :
    ∃ w : Fin r → ℤ, Counts w (Nat.card G - 1) ∧ f w = f z ∧
      ∀ j, 0 ≤ z j → w j ≤ z j := by
  let := Fintype.ofFinite G
  let I := Σ j : Fin r, Fin (IP.residue G (z j))
  let a : I → Fin r := fun i ↦ i.1
  let x : I → Fin r → ℤ := fun i ↦ Pi.single (a i) 1
  have nonneg (i : I) (j : Fin r) : 0 ≤ x i j := by
    simp only [x,Pi.single_apply]; split <;> decide
  have full : (∑ i, f (x i)) = f z := by
    rw [Fintype.sum_sigma]
    simp only [x,a,sum_const,card_univ,Fintype.card_fin,IP.residue_smul]
    exact IP.evaluate_coordinates f z
  obtain ⟨s,sub,he,hs⟩ := IP.short_subsum (fun i ↦ f (x i)) univ
  refine ⟨∑ i ∈ s, x i,⟨?_,?_⟩, by rw [map_sum,he,full],?_⟩
  · intro j
    rw [Finset.sum_apply]
    exact sum_nonneg fun i _ ↦ nonneg i j
  · simp only [Finset.sum_apply]
    rw [sum_comm,Nat.card_eq_fintype_card]
    have one (i : I) : ∑ j, x i j = 1 := by simp [x,Pi.single_apply]
    simp only [one,sum_const,nsmul_eq_mul,mul_one]
    omega
  · intro j hj
    rw [Finset.sum_apply]
    refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ nonneg i j)).trans ?_
    rw [Fintype.sum_sigma]
    have e (i : Fin r) : (∑ b : Fin (IP.residue G (z i)), x ⟨i,b⟩ j) =
        if i = j then (IP.residue G (z i) : ℤ) else 0 := by
      by_cases hij : i = j
      · subst i; simp [x,a,Pi.single_apply]
      · simp [x,a,hij,Ne.symm hij]
    simp_rw [e]
    rw [sum_ite_eq' _ j, ite_eq_left (mem_univ _)]
    have hG : 0 < (Fintype.card G : ℤ) := by exact_mod_cast Fintype.card_pos
    rw [IP.residue,Int.toNat_of_nonneg (Int.emod_nonneg _ hG.ne')]
    rw [Int.emod_def]
    exact sub_le_self _ (mul_nonneg hG.le (Int.ediv_nonneg hj hG.le))

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
