import GeneralDeltaIP.AstraTree.Readings

/-! # Width bounds and the enumeration of interface fibers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Module
open scoped BigOperators

variable {n m W b c : ℕ} {L : Space n} {a : Vec ℚ n} {S A B C : Mask n}
  {x y z l u : Vec ℤ n} {Q : Mat ℤ m n}

def lower (Q : Mat ℤ m n) (l u : Vec ℤ n) : Vec ℤ m :=
  fun i ↦ ∑ j, min (Q i j * l j) (Q i j * u j)

theorem within_pad (h : Point L a S l u x) : pad S l ≤ x ∧ x ≤ pad S u := by
  suffices ∀ j, pad S l j ≤ x j ∧ x j ≤ pad S u j from
    ⟨fun j ↦ (this j).1,fun j ↦ (this j).2⟩
  intro j
  by_cases hj : j ∈ S
  · simpa [hj] using h.2 j hj
  simp [hj,pad_eq.mp h.known j hj]

theorem width_pad (h : Width S l u W) (j : Fin n) : pad S u j - pad S l j ≤ (W : ℤ) := by
  by_cases hj : j ∈ S
  · simpa [hj] using h j hj
  simp [hj]

theorem scalar_range {x l u q : ℤ} (hx : l ≤ x ∧ x ≤ u) (w : u-l ≤ W)
    (e : q.natAbs ≤ c) : min (q*l) (q*u) ≤ q*x ∧ q*x ≤ min (q*l) (q*u) + (c : ℤ)*W := by
  have e' : |q| ≤ (c : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast e
  rcases le_total 0 q with p|p
  · rw [min_eq_left (mul_le_mul_of_nonneg_left (hx.1.trans hx.2) p)]
    refine ⟨mul_le_mul_of_nonneg_left hx.1 p,?_⟩
    have k := mul_le_mul (le_trans (le_abs_self q) e') (show x-l ≤ (W : ℤ) by omega)
      (sub_nonneg.mpr hx.1) (Int.natCast_nonneg c)
    linarith
  rw [min_eq_right (mul_le_mul_of_nonpos_left (hx.1.trans hx.2) p)]
  refine ⟨mul_le_mul_of_nonpos_left hx.2 p,?_⟩
  have k := mul_le_mul (le_trans (neg_le_abs q) e') (show u-x ≤ (W : ℤ) by omega)
    (sub_nonneg.mpr hx.2) (Int.natCast_nonneg c)
  linarith

theorem number {z a : ℤ} {h : ℕ} (l : a ≤ z) (u : z ≤ a + h) :
    ∃ j : Fin (1+h), z = a + (j.val : ℤ) :=
  ⟨⟨(z-a).toNat,by omega⟩, by simp; omega⟩

theorem in_range (h : Point L a S l u x) (w : Width S l u W) (q : small Q c) :
    ∃ z : Fin m → Fin (1+n*c*W), Q *ᵥ x =
      fun j ↦ lower Q (pad S l) (pad S u) j + (z j).val := by
  have f (i : Fin m) (j : Fin n) := scalar_range
    ⟨(within_pad h).1 j,(within_pad h).2 j⟩ (width_pad w j) (q i j)
  have t (i : Fin m) : ∃ j : Fin (1+n*c*W), (Q *ᵥ x) i =
      lower Q (pad S l) (pad S u) i + (j.val : ℤ) := by
    apply number
    · exact Finset.sum_le_sum fun j _ ↦ (f i j).1
    change ∑ j, Q i j * x j ≤ _
    refine (Finset.sum_le_sum fun j _ ↦ (f i j).2).trans_eq ?_
    simp [lower,Finset.sum_add_distrib,mul_assoc]
  choose z hz using t
  exact ⟨z,funext hz⟩

theorem Count.mono (h : Count L a S W b) (e : b ≤ c) : Count L a S W c :=
  fun _ _ w _ _ p i ↦ (h _ _ w _ p i).trans e

theorem count_all (L : Space n) (a : Vec ℚ n) (S : Mask n) (W : ℕ) :
    Count L a S W ((1+W)^n) := by
  intro l u w d x hx h
  have ex (i : Fin d) (j : Fin n) := number (h := W) (z := x i j) (a := pad S l j) ((within_pad (hx i)).1 j)
    (((within_pad (hx i)).2 j).trans ((sub_le_iff_le_add.mp (width_pad w j)).trans_eq (add_comm _ _)))
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j e
    apply h
    have t : x i = x j := by ext p; rw [hf i p,hf j p,e]
    rw [t]; exact Same.refl _ _
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

theorem count_omega (L : Space n) (a : Vec ℚ n) (S : Mask n) (W : ℕ) :
    Count L a S W (omega L a S W) :=
  Nat.sInf_mem (s := {b | Count L a S W b}) ⟨_,count_all L a S W⟩

theorem Count.le (h : Count L a S W b) : omega L a S W ≤ b :=
  Nat.sInf_le (s := {b | Count L a S W b}) h

theorem counting : Counting := by
  intro n m L a S W c Q q h
  obtain ⟨P,hp⟩ := Cap.exists_presentation (proj L S)
  have p : Cap.rowSpace Pᵀᵀ = proj L S := hp.2
  have r : small (rows h p) c := fun i j ↦ q (pick h p i) j
  constructor
  · intro l u w d x hx uniq
    choose f hf using fun i ↦ in_range (hx i) w r
    have inj : Function.Injective f := by
      intro i j e
      apply uniq
      rw [detects_eq (detects_rows h p) (hx i).1 (hx j).1,hf i,hf j,e]
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj
  intro l u w
  exact ⟨pick h p,lower (rows h p) (pad S l) (pad S u),
    fun _ ↦ enumerate (detects_rows h p) (hits h p) _ _,fun _ hx ↦ in_range hx w r⟩

end GroupOptimization.GeneralDeltaIP.Astra.Shore
