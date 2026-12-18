import GroupOptimization.GroupConstrainedIP.Lemmas.MinorBounds
import Challenges.GroupConstrainedIP.Lemmas.PrefixData

noncomputable section
/-!
# Eliminating a basis of the preceding equations

Paper II, Appendix G, normalization of the added rows. Write A for
the transpose of a basis of preceding rows. A determinant-scaled
residual vanishes on the pivot indices. Each residual entry is a
maximal minor of the extended matrix.
-/

namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset Circuits MinorBounds

variable {n r : ℕ} (A : Mat ℤ n r) (K : Fin r → Fin n) (w : Vec ℤ n)

def prepend : Mat ℤ n (r + 1) := Matrix.of fun i ↦ Fin.cons (w i) (A i)

def coeff := (A.submatrix K id).adjugate *ᵥ (w ∘ K)

def raw := orderedDet A K • w - A *ᵥ coeff A K w

theorem raw_eq (x : Vec ℤ n) :
    raw A K w ⬝ᵥ x = orderedDet A K * (w ⬝ᵥ x) - coeff A K w ⬝ᵥ Aᵀ *ᵥ x := by
  rw [raw, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]

theorem raw_zero (i : Fin r) : raw A K w (K i) = 0 := by
  have he : A.submatrix K id *ᵥ coeff A K w = orderedDet A K • (w ∘ K) := by
    rw [coeff, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, orderedDet]
  exact sub_eq_zero.mpr (congrFun he i).symm

theorem prepend_col (i : Fin n) (j : Fin r) : prepend A w i j.succ = A i j := by
  simp [prepend]

theorem residual_minor (hd : orderedDet A K ≠ 0) (j : Fin n) :
    raw A K w j = orderedDet (prepend A w) (Fin.cons j K) := by
  let J : Fin (r + 1) → Fin n := Fin.cons j K
  let M := (prepend A w).submatrix J id
  let c : Vec ℤ (r + 1) := Fin.cons (orderedDet A K) (-coeff A K w)
  let v := fun k ↦ ∑ i, c i • M k i
  have hv (k) : v k = raw A K w (J k) := by
    unfold v
    rw [Fin.sum_univ_succ]
    simp only [M, c, submatrix_apply, id_eq, Fin.cons_zero, Fin.cons_succ, Pi.neg_apply,
      smul_eq_mul, prepend_col, neg_mul, sum_neg_distrib]
    simp [raw, prepend, mulVec, dotProduct, sub_eq_add_neg, mul_comm]
  have he := det_updateCol_sum M 0 c
  change (M.updateCol 0 v).det = orderedDet A K * M.det at he
  rw [det_succ_column_zero, Fin.sum_univ_succ] at he
  have hz (k : Fin r) : (M.updateCol 0 v) k.succ 0 = 0 := by
    simp [hv, J, raw_zero]
  have hm : (M.updateCol 0 v).submatrix (0 : Fin (r+1)).succAbove Fin.succ =
      A.submatrix K id := by
    ext i l
    simp [M, J, prepend]
  simp only [hz, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, hm, updateCol_self, hv, J, Fin.cons_zero] at he
  exact mul_left_cancel₀ hd ((mul_comm _ _).trans he)

def content := univ.gcd (magn A)

theorem content_dvd (J : Fin (r+1) → Fin n) :
    (content A : ℤ) ∣ orderedDet (prepend A w) J := by
  rw [orderedDet, det_succ_column_zero]
  refine dvd_sum fun i _ ↦ dvd_mul_of_dvd_right ?_ _
  have he : ((prepend A w).submatrix J id).submatrix i.succAbove Fin.succ =
      A.submatrix (J ∘ i.succAbove) id := by
    ext a b
    simp [prepend]
  rw [he]
  exact Int.natCast_dvd.mpr (gcd_dvd (f := magn A) (mem_univ (J ∘ i.succAbove)))

end GroupOptimization.GroupConstrainedIP.RowBound
/-!
# A basis adapted to a circuit

All but one member of a circuit support fit into a column basis
of the equations. Complement the basis adapted to that circuit
in a frame of the orthogonal space.
-/

namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset Circuits MinorBounds

variable {n r : ℕ} {A : Mat ℤ n r} {f : Vec ℤ n}

theorem adapted_support (ha : Full A) (hf : GroupConstrainedIP.Circuit (kernel Aᵀ) f) :
    ∃ (K : Fin r → Fin n) (j : Fin n), orderedDet A K ≠ 0 ∧ f j ≠ 0 ∧
      ∀ i, f i ≠ 0 → i ≠ j → i ∈ Set.range K := by
  have ho : Decomposition.RepresentsSupports (orth (columns A)) := by
    rw [orth_columns]
    exact Decomposition.of_kernel Aᵀ
  obtain ⟨s, B, hb, he⟩ := frame ho
  have hc : MinorBounds.Circuit (columns B) f := by
    rw [he, orth_columns]
    refine ⟨⟨realVec_eq_zero.not.mpr hf.1,hf.2.1,fun y hy hn ↦ ?_⟩,hf.2.2.1⟩
    rw [support_realVec]
    exact hf.2.2.2 y hn hy
  obtain ⟨j, hj⟩ := exists_coord hf.1
  obtain ⟨J, l, hJ, rfl, hz⟩ := adapted hb hc.elementary
    (show realVec f j ≠ 0 by simpa [realVec])
  have hd := orth_dim A
  rw [ha.dim, ← he, hb.dim] at hd
  obtain ⟨e, rfl⟩ := extend_right hd (injective_of_det hJ)
  obtain ⟨I, hI⟩ := ha.nonzero
  obtain ⟨t, rfl⟩ := extend_left hd (injective_of_det (Int.natAbs_ne_zero.mp hI))
  have hK : magn A (left e) ≠ 0 :=
    left_ne_zero_of_mul (a := magn A (left e)) (b := magn B (right t)) (by
      rw [complementary (orth_mul he.le)]
      exact mul_ne_zero hI (Int.natAbs_ne_zero.mpr hJ))
  refine ⟨left e, right e l, Int.natAbs_ne_zero.mp hK, hj, ?_⟩
  intro i hi hn
  obtain ⟨k, rfl⟩ := e.surjective i
  cases k with
  | inl k => exact ⟨k, rfl⟩
  | inr k =>
    have hk : k ≠ l := fun h ↦ hn (congrArg (right e) h)
    exact (hi (by simpa [realVec, right] using hz k hk)).elim

variable {K : Fin r → Fin n} {j : Fin n}

theorem expand_on_support (hk : orderedDet A K ≠ 0)
    (hf : Aᵀ *ᵥ f = 0) (hs : ∀ i, f i ≠ 0 → i ≠ j → i ∈ Set.range K)
    (w : Vec ℤ n) :
    orderedDet A K * (w ⬝ᵥ f) = orderedDet (prepend A w) (Fin.cons j K) * f j := by
  have he := raw_eq A K w f
  rw [hf, dotProduct_zero, sub_zero] at he
  rw [← he, dotProduct, sum_eq_single j, residual_minor A K w hk]
  · intro i _ hi
    by_cases hz : f i = 0
    · rw [hz, mul_zero]
    obtain ⟨k, rfl⟩ := hs i hz hi
    rw [raw_zero, zero_mul]
  simp

theorem scale_divides (hk : orderedDet A K ≠ 0) (hf : GroupConstrainedIP.Circuit (kernel Aᵀ) f)
    (hs : ∀ i, f i ≠ 0 → i ≠ j → i ∈ Set.range K) :
    content A * (f j).natAbs ∣ magn A K := by
  have hd : content A * (f j).natAbs ∣ univ.gcd (fun i ↦ magn A K * (f i).natAbs) := by
    refine dvd_gcd fun i _ ↦ ?_
    have he := expand_on_support hk (mem_null.mp hf.2.1) hs (Pi.single i 1)
    rw [single_dotProduct, one_mul] at he
    rw [magn, ← Int.natAbs_mul, he, Int.natAbs_mul]
    exact mul_dvd_mul (Int.natCast_dvd.mp (content_dvd A _ _)) (dvd_refl _)
  simpa only [Finset.gcd_mul_left, normalize_eq, hf.2.2.1, mul_one] using hd

theorem content_pos (ha : Full A) : 0 < content A :=
  Nat.pos_of_ne_zero (content_ne_zero ha.nonzero)

theorem minor_bound (A : Mat ℤ n r) (K : Fin r → Fin n) :
    magn A K ≤ height A * content A := by
  rw [mul_comm]
  exact entry_le (magn A) K

theorem evaluated_bound (ha : Full A) (hf : GroupConstrainedIP.Circuit (kernel Aᵀ) f) (w : Vec ℤ n) :
    content A * (w ⬝ᵥ f).natAbs ≤ height (prepend A w) * content (prepend A w) := by
  obtain ⟨K, j, hk, hj, hs⟩ := adapted_support ha hf
  have he := congrArg Int.natAbs (expand_on_support hk (mem_null.mp hf.2.1) hs w)
  rw [Int.natAbs_mul, Int.natAbs_mul] at he
  have hn : 0 < magn A K := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hj))
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd hn (scale_divides hk hf hs))).trans
    (he.trans_le (Nat.mul_le_mul_right _ (minor_bound _ _)))

end GroupOptimization.GroupConstrainedIP.RowBound
/-!
# A bounded search for a divisor of a residual row

Paper II, Appendix G, row normalization. Do not compute a gcd by a
magnitude-dependent Euclidean loop. Divide each absolute residual entry
by each of 1,...,D, and retain the largest positive common divisor
found this way or 1. A nonzero residual guarantees that this divisor
is at least the content of the extended matrix.
-/

namespace GroupOptimization.GroupConstrainedIP.RowBound

open Polyhedra Matrix Finset Circuits MinorBounds

variable {n r D : ℕ} {A : Mat ℤ n r} {K : Fin r → Fin n} {w : Vec ℤ n}

def common (x : Vec ℤ n) (t : ℕ) : Prop := 0 < t ∧ ∀ i, (t : ℤ) ∣ x i

instance (x : Vec ℤ n) (t : ℕ) : Decidable (common x t) := by
  unfold common
  infer_instance

def candidates (D : ℕ) (x : Vec ℤ n) : List ℕ :=
  (((List.finRange n) ×ˢ List.range D).map
    (fun p ↦ (x p.1).natAbs / (p.2 + 1))).filter fun t ↦ decide (common x t)

def divisor (D : ℕ) (x : Vec ℤ n) :=
  (1 :: candidates D x).max (List.cons_ne_nil _ _)

theorem divisor_ok (D : ℕ) (x : Vec ℤ n) : common x (divisor D x) := by
  have hm : divisor D x ∈ 1 :: candidates D x := List.max_mem _
  rcases List.mem_cons.mp hm with he | he
  · rw [he]
    simp [common]
  exact of_decide_eq_true (List.mem_filter.mp he).2

theorem divisor_large {x : Vec ℤ n} {t : ℕ} (h : common x t)
    {i : Fin n} (hn : x i ≠ 0) (hu : (x i).natAbs ≤ D * t) :
    t ≤ divisor D x := by
  obtain ⟨ht, hd⟩ := h
  obtain ⟨a, ha⟩ := (Int.natCast_dvd.mp (hd i))
  have hp := Int.natAbs_ne_zero.mpr hn
  rw [ha] at hp hu
  have hb : a ≤ D := Nat.le_of_mul_le_mul_left (hu.trans_eq (mul_comm D t)) ht
  cases a with
  | zero => simp at hp
  | succ a =>
    apply List.le_max_of_mem
    refine List.mem_cons.mpr (Or.inr (List.mem_filter.mpr ⟨?_, decide_eq_true ⟨ht, hd⟩⟩))
    refine List.mem_map.mpr ⟨(i,a), List.mem_product.mpr
      ⟨List.mem_finRange i, List.mem_range.mpr hb⟩, ?_⟩
    change (x i).natAbs / (a+1) = t
    rw [ha, Nat.mul_div_cancel _ (by omega)]

def divided (D : ℕ) (x : Vec ℤ n) : Vec ℤ n := fun i ↦ x i / (divisor D x : ℤ)

theorem scale_divided (D : ℕ) (x : Vec ℤ n) :
    (divisor D x : ℤ) • divided D x = x := by
  ext i
  exact Int.mul_ediv_cancel' ((divisor_ok D x).2 i)

theorem row_divisor (hk : orderedDet A K ≠ 0) (hn : raw A K w ≠ 0)
    (hd : μ (columns (prepend A w)) ≤ D) :
    content (prepend A w) ≤ divisor D (raw A K w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hf : Full (prepend A w) := full_iff.mpr ⟨Fin.cons i K, by
    rw [← residual_minor _ _ _ hk]; exact hi⟩
  rw [hf.mu_eq] at hd
  apply divisor_large (i := i) ⟨content_pos hf, ?_⟩ hi
  · rw [residual_minor A K w hk]
    exact (minor_bound _ _).trans (Nat.mul_le_mul_right _ hd)
  intro j
  rw [residual_minor A K w hk]
  exact Int.natCast_dvd.mpr (gcd_dvd (f := magn (prepend A w)) (mem_univ _))

theorem divided_le (hk : orderedDet A K ≠ 0) (hd : μ (columns (prepend A w)) ≤ D)
    (i : Fin n) : (divided D (raw A K w) i).natAbs ≤ D := by
  by_cases hn : raw A K w = 0
  · simp [hn, divided]
  have ht := row_divisor hk hn hd
  have hf : Full (prepend A w) := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact full_iff.mpr ⟨Fin.cons j K, by rw [← residual_minor _ _ _ hk]; exact hj⟩
  rw [hf.mu_eq] at hd
  apply Nat.le_of_mul_le_mul_left _ (divisor_ok D (raw A K w)).1
  have he := congrArg Int.natAbs (congrFun (scale_divided D (raw A K w)) i)
  rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at he
  rw [he, residual_minor A K w hk i, mul_comm _ D]
  exact (minor_bound _ _).trans (Nat.mul_le_mul hd ht)

theorem divided_gain (hk : orderedDet A K ≠ 0) (ha : μ (columns A) ≤ D)
    (hd : μ (columns (prepend A w)) ≤ D) {f : Vec ℤ n} (hf : GroupConstrainedIP.Circuit (kernel Aᵀ) f) :
    (divided D (raw A K w) ⬝ᵥ f).natAbs ≤ D ^ 2 := by
  by_cases hn : raw A K w = 0
  · have he : divided D (raw A K w) = 0 := by ext; simp [hn, divided]
    simp [he]
  have ht := row_divisor hk hn hd
  have hu : Full A := full_iff.mpr ⟨K, hk⟩
  have hv : Full (prepend A w) := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact full_iff.mpr ⟨Fin.cons j K, by rw [← residual_minor _ _ _ hk]; exact hj⟩
  rw [hu.mu_eq] at ha
  rw [hv.mu_eq] at hd
  have he := congrArg Int.natAbs (congrArg (fun u ↦ u ⬝ᵥ f) (scale_divided D (raw A K w)))
  rw [smul_dotProduct, smul_eq_mul, raw_eq, (mem_null.mp hf.2.1), dotProduct_zero, sub_zero, Int.natAbs_mul,
    Int.natAbs_natCast, Int.natAbs_mul] at he
  apply Nat.le_of_mul_le_mul_left _ (divisor_ok D (raw A K w)).1
  rw [he]
  calc
    _ ≤ D * content A * (w ⬝ᵥ f).natAbs :=
      Nat.mul_le_mul_right _ ((minor_bound A K).trans (Nat.mul_le_mul_right _ ha))
    _ ≤ D * (D * divisor D (raw A K w)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ((evaluated_bound hu hf w).trans (Nat.mul_le_mul hd ht))
    _ = _ := by ring

end GroupOptimization.GroupConstrainedIP.RowBound
