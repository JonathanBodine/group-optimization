import GeneralDeltaIP.Paper6.Blocks

/-! # Strict two-sided exchange, Lemma 6.2(1)

This refines Paper II's `Distance.round_sum`. Keeping the sum of the
fractional coefficients strictly below n also handles an empty expansion. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP Finset GroupConstrainedIP Circuits
open GroupConstrainedIP.Distance GroupConstrainedIP.MinorBounds

open private conforms_sum conforms_add coord_bound from
  GroupOptimization.GroupConstrainedIP.Lemmas.RoundingDisplacements

variable {m n k Δ : ℕ} {A : Mat ℤ m n} {G : Type} [AddCommGroup G]

private theorem strictRound [Fintype G] (P : Vec ℤ n →+ Vec ℝ m) (label : Vec ℤ n →+ G)
    {x : Vec ℝ m} {v : Fin k → Vec ℤ n} {a : Fin k → ℝ}
    (hn : 0 < n) (hk : k ≤ n) (hΔ : 0 < Δ)
    (h : ∀ j, Conforms (P (v j)) x) (hv : ∀ j i, |P (v j) i| ≤ (Δ : ℝ))
    (ha : ∀ j, 0 ≤ a j) (he : (∑ j, a j • P (v j)) = x) :
    ∃ d : Vec ℤ n, label d = 0 ∧ Conforms (P d) x ∧ Conforms (x - P d) x ∧
      ∀ i, |(x - P d) i| < ((n + Fintype.card G - 1 : ℕ) : ℝ) * Δ := by
  classical
  let r (j : Fin k) := a j - (⌊a j⌋₊ : ℝ)
  have hr (j : Fin k) : 0 ≤ r j := sub_nonneg.mpr (Nat.floor_le (ha j))
  have hu (j : Fin k) : r j < 1 := by
    unfold r
    exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  let f (j : Fin k) : Fin m → ℝ := r j • P (v j)
  have hc (j : Fin k) : Conforms (f j) x := (h j).scale (hr j)
  have hb (j : Fin k) (i : Fin m) : |f j i| ≤ r j * (Δ : ℝ) := by
    rw [show f j i = r j * P (v j) i from rfl, abs_mul, abs_of_nonneg (hr j)]
    exact mul_le_mul_of_nonneg_left (hv j i) (hr j)
  let s : Finset (Σ _ : Fin k, ℕ) := univ.sigma fun j ↦ range ⌊a j⌋₊
  let w (e : Σ _ : Fin k, ℕ) := v e.1
  have split : (∑ j, f j) + (∑ e ∈ s, P (w e)) = x := by
    rw [← he]
    unfold s
    rw [sum_sigma, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [w, f, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul,
      r, sub_add_cancel]
  obtain ⟨t, ht, hg, hcard⟩ := Decomposition.short_subsum (fun e ↦ label (w e)) s
  let d := ∑ e ∈ s \ t, w e
  have hd : label d = 0 := by
    unfold d
    rw [map_sum, sum_sdiff_eq_sub ht, hg, sub_self]
  have hp : P d = ∑ e ∈ s \ t, P (w e) := map_sum _ _ _
  have rem : x - P d = (∑ j, f j) + ∑ e ∈ t, P (w e) := by
    rw [hp, sum_sdiff_eq_sub ht, ← split]
    abel
  refine ⟨d, hd, ?_, ?_, fun i ↦ ?_⟩
  · rw [hp]
    exact conforms_sum _ fun e ↦ h e.1
  · rw [rem]
    exact conforms_add (conforms_sum _ hc) (conforms_sum _ fun e ↦ h e.1)
  have lt : ∑ j, r j < (n : ℝ) := by
    by_cases hk0 : k = 0
    · subst k
      simpa using (Nat.cast_pos (α := ℝ)).mpr hn
    let _ : NeZero k := ⟨hk0⟩
    calc
      ∑ j, r j < ∑ _ : Fin k, (1 : ℝ) :=
        sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦ hu j
      _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr hk
  have small : |(∑ j, f j) i| < (n : ℝ) * Δ := by
    rw [Finset.sum_apply]
    refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ hb j i)) ?_
    rw [← sum_mul]
    exact mul_lt_mul_of_pos_right lt (by exact_mod_cast hΔ)
  have whole := coord_bound (v := fun e ↦ P (w e)) t (B := fun _ ↦ Δ) (fun e ↦ hv e.1) i
  rw [rem, Pi.add_apply]
  refine lt_of_le_of_lt (abs_add_le _ _) ((add_lt_add_of_lt_of_le small whole).trans_le ?_)
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)

theorem BlockBound.delta (h : BlockBound A Δ) : 0 < Δ := by
  have hm : 0 < m := by
    have le := h.full.fintype_card_le_finrank
    simp only [Fintype.card_fin,Module.finrank_pi] at le
    exact h.pos.trans_le le
  obtain ⟨B,_⟩ := h.cover ⟨0,hm⟩
  obtain ⟨f,hf⟩ := Full.nonzero B.full
  exact (Nat.pos_of_ne_zero hf).trans_le (B.minors f)

private theorem lift (h : BlockBound A Δ) {g : Vec ℤ m}
    (hg : GroupConstrainedIP.Circuit (columns A) g) :
    ∃ (d : Vec ℤ n) (a : ℝ), 0 < a ∧ realMat A *ᵥ intVec ℝ d = a • intVec ℝ g ∧
      ∀ i, |(realMat A *ᵥ intVec ℝ d) i| ≤ (Δ : ℝ) := by
  have hel : Elementary (columns A) (realVec g) := by
    refine ⟨mt realVec_eq_zero.mp hg.1,hg.2.1,fun y hy hne hs ↦ ?_⟩
    rw [support_realVec] at hs ⊢
    exact hg.2.2.2 y hne hy hs
  obtain ⟨d,a,ha,he,hb⟩ := h.lift hel
  rw [realVec_mulVec] at he
  refine ⟨d,a,ha,he,fun i ↦ ?_⟩
  change |(realMat A *ᵥ realVec d) i| ≤ _
  rw [← realVec_mulVec,realVec_apply]
  exact_mod_cast (show |(A *ᵥ d) i| ≤ (Δ : ℤ) by
    rw [← Int.natCast_natAbs]; exact_mod_cast hb i)

private theorem exchanged {x y d : Vec ℝ m} (hd : Conforms d (y-x))
    (hr : Conforms (y-x-d) (y-x)) (i : Fin m) :
    x i + d i ∈ Set.uIcc (x i) (y i) ∧ y i - d i ∈ Set.uIcc (x i) (y i) := by
  have h₁ := hd i
  have h₂ := hr i
  simp only [Pi.sub_apply] at h₁ h₂
  rw [Set.mem_uIcc,Set.mem_uIcc]
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · have p := sub_pos.mpr h
    constructor <;> left <;> constructor <;>
      linarith [nonneg_of_mul_nonneg_left h₁.2 p,nonneg_of_mul_nonneg_left h₂.2 p]
  · have := h₁.1 (sub_eq_zero.mpr h.symm)
    constructor <;> left <;> constructor <;> linarith
  have p := sub_neg.mpr h
  constructor <;> right <;> constructor <;>
    linarith [nonpos_of_mul_nonneg_left h₁.2 p,nonpos_of_mul_nonneg_left h₂.2 p]

theorem realExchange : RealExchange := by
  intro m n Δ A h G add fin φ v z
  classical
  let _ := Fintype.ofFinite φ.range
  let P := (realMat A).mulVecLin
  let x := P (intVec ℝ z) - P v
  have hx : x ∈ columns A := ⟨intVec ℝ z - v,map_sub P _ _⟩
  have hu : RationalSpace (columns A) := ⟨n,A,rfl⟩
  obtain ⟨k,hk,f,c,⟨hf,he⟩,hc⟩ := (conformalDecomposition _ _ hu).1 x hx
  choose w b hb hw hB using fun j ↦ lift h (hf j).1
  let a (j) := c j / b j
  have ha (j) : 0 ≤ a j := (div_pos (hc j) (hb j)).le
  have hconf (j) : Conforms (Distance.image P (w j)) x := by
    change Conforms (realMat A *ᵥ intVec ℝ (w j)) x
    rw [hw]
    apply Conforms.scale _ (hb j).le
    intro i
    refine ⟨fun e ↦ Int.cast_eq_zero.mpr (((hf j).2 i).1 e),?_⟩
    rw [mul_comm]; exact ((hf j).2 i).2
  have he' : (∑ j, a j • Distance.image P (w j)) = x := by
    refine Eq.trans ?_ he.symm
    refine sum_congr rfl fun j _ ↦ ?_
    change a j • (realMat A *ᵥ intVec ℝ (w j)) = _
    rw [hw,smul_smul,show a j * b j = c j from div_mul_cancel₀ _ (hb j).ne']
  rw [Full.dim h.full] at hk
  obtain ⟨d,hd,hp,hr,hm⟩ := strictRound (Distance.image P) φ.rangeRestrict
    (v := w) h.pos hk h.delta hconf hB ha he'
  have sub : intVec ℝ (z-d) = intVec ℝ z - intVec ℝ d := by ext; simp [intVec]
  refine ⟨d,congrArg Subtype.val hd,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card,sub,mulVec_sub,mulVec_sub,sub_right_comm]
    exact hm i
  rw [sub,mulVec_add,mulVec_sub]
  exact exchanged hp hr i

end GroupOptimization.GeneralDeltaIP.Paper.S6
