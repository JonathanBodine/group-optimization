import GeneralDeltaChallenges.Paper7Rounding
import GeneralDeltaIP.Paper7.Sparse
import GeneralDeltaIP.UnionPacking.Results
import GeneralDeltaIP.LocalStep.Results
import GeneralDeltaIP.ClassReduction.Binary

/-! # The copy test on a maximum binary partition

We apply support reduction to the signed gains first. Only the independent
subfamily is submitted to the test, so its union packs at most r words.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Finset Gain Gain.LocalStep Gain.SignedCopies

variable {N m h r L c : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}
  {ε δ : ℝ}

/-- The conclusion of the test with the signed copies already chosen. -/
def SectionTest (U : Matrix (Fin h) (Fin N) ℤ) (V : Matrix (Fin r) (Fin N) ℤ)
    (ε : ℝ) (L : ℕ) : Prop :=
  ∀ σ : Fin N → ℤ, (∀ i, |σ i| = 1) → ∀ J : Finset (Fin N),
    U *ᵥ (fun i => if i ∈ J then 1 else 0) = 0 → PackLimit U J r →
    ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), On J x → (∀ i, 0 ≤ x i ∧ x i ≤ ε) →
    realMatrix (signedCols U σ) *ᵥ x = 0 →
    realMatrix (signedCols V σ) *ᵥ x = (L : ℝ) • realGain p →
      ∃ y : Fin N → ℤ, On J y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧
        signedCols U σ *ᵥ y = 0 ∧ signedCols V σ *ᵥ y = (L : ℤ) • p

private theorem nonnegative_weights (D : Finset (Fin m)) {u : Fin m → ℚ}
    (pos : ∀ i ∈ D, 0 ≤ u i) (cost : ((∑ i ∈ D, u i : ℚ) : ℝ) ≤ ε) (i) :
    0 ≤ (if i ∈ D then (u i : ℝ) else 0) ∧ (if i ∈ D then (u i : ℝ) else 0) ≤ ε := by
  have h : ∀ i ∈ D, 0 ≤ (u i : ℝ) := fun i hi => by exact_mod_cast pos i hi
  rw [Rat.cast_sum] at cost
  split
  · next hi => exact ⟨h _ hi,(single_le_sum h hi).trans cost⟩
  exact ⟨le_rfl,(sum_nonneg h).trans cost⟩

private theorem on_independent (test : SectionTest T W ε L)
    (hz : ∀ i, z i = 0 ∨ z i = 1) (part : Maximum T z f)
    {D : Finset (Fin m)} {s : Fin m → ℤ} {u : Fin m → ℚ} {p : Fin r → ℤ}
    (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1) (sub : D ⊆ active s)
    (ind : LinearIndependent ℚ (fun i : D => ratGain (readings W f i.val)))
    (pos : ∀ i ∈ D, 0 ≤ u i) (cost : ((∑ i ∈ D, u i : ℚ) : ℝ) ≤ ε)
    (gain : ∑ i ∈ D, (u i * (s i : ℚ)) • ratGain (readings W f i) = (L : ℚ) • ratGain p) :
    ∃ y : Fin N → ℤ, T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p ∧
      ∀ j, min 0 (SignedUnion f s j) ≤ y j ∧ y j ≤ max 0 (SignedUnion f s j) := by
  let F := unionSupport f D
  let b := fun i => if i ∈ D then (u i : ℝ) else 0
  let x := weighted f s b
  let σ := fun j => direction (SignedUnion f s j)
  have units : ∀ j, |σ j| = 1 := fun _ => SignedCopies.unit _
  have size : D.card ≤ r := by
    simpa [Module.finrank_pi] using ind.fintype_card_le_finrank
  have pack : PackLimit T F r := fun k g hg load =>
    (unionPacking T z hz f part D k g hg load).trans size
  have ker : T *ᵥ (fun j => if j ∈ F then 1 else 0) = 0 := by
    rw [← funext (part.toPartition.union_entry hz D),mulVec_sum]
    exact sum_eq_zero fun i _ => part.ker i
  have hb : ∀ i, 0 ≤ b i ∧ b i ≤ ε := nonnegative_weights D pos cost
  have off : On F x := by
    intro j hj
    unfold x weighted
    rw [Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ D
    · have he : f i j = 0 := by_contra fun e => hj (mem_filter.mpr ⟨mem_univ _,i,hi,e⟩)
      simp [realGain,he]
    · simp [b,hi]
  have incl : F ⊆ unionSupport f (active s) := by
    intro j hj
    obtain ⟨i,hi,e⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,i,sub hi,e⟩
  have coord := fun {j} (hj : j ∈ F) => coordinate part.toPartition hz hs hb (incl hj)
  have supp : On F (fun j => |x j|) := fun j hj => abs_eq_zero.mpr (off j hj)
  have box (j) : 0 ≤ |x j| ∧ |x j| ≤ ε := by
    refine ⟨abs_nonneg _,?_⟩
    by_cases hj : j ∈ F
    · exact (coord hj).2.1
    rw [off j hj,abs_zero]
    exact (show 0 ≤ ((∑ i ∈ D, u i : ℚ) : ℝ) by exact_mod_cast sum_nonneg pos).trans cost
  have restore : (fun j => (σ j : ℝ) * |x j|) = x := by
    funext j
    by_cases hj : j ∈ F
    · exact (coord hj).2.2
    rw [off j hj,abs_zero,mul_zero]
  have he : realMatrix W *ᵥ x = (L : ℝ) • realGain p := by
    rw [weighted_reading]
    have he : ∑ i ∈ D, ((u i : ℝ) * (s i : ℝ)) • realGain (readings W f i) = (L : ℝ) • realGain p := by
      funext j
      have h := congrFun gain j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ratGain] at h
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,realGain]
      exact_mod_cast h
    simpa [b,ite_mul,ite_smul] using he
  obtain ⟨y,hy,word,yt,yw⟩ := test σ units F ker pack (fun j => |x j|) p supp box
    (by change realMatrix (orient T σ) *ᵥ _ = _
        rw [real_orient_mul,restore]; exact weighted_kernel part.toPartition s b)
    (by change realMatrix (orient W σ) *ᵥ _ = _
        rw [real_orient_mul,restore]; exact he)
  change orient T σ *ᵥ y = 0 at yt
  change orient W σ *ᵥ y = _ at yw
  rw [orient_mul] at yt yw
  refine ⟨_,yt,yw,fun j => conform ?_⟩
  rw [Int.natCast_natAbs]
  by_cases hj : j ∈ F
  · rw [(coord hj).1]
    have := word j
    omega
  rw [hy j hj]
  exact ⟨le_rfl,abs_nonneg _⟩

theorem SectionTest.parts (test : SectionTest T W ε L)
    (hz : ∀ i, z i = 0 ∨ z i = 1) (part : Maximum T z f)
    (hd : 0 ≤ δ) (small : (c : ℝ) * δ ≤ ε) : OnParts T W f c L δ := by
  intro s b p signs size box read
  let A := active s
  have hs (i) (hi : i ∈ A) : |s i| = 1 := by
    have hn := (mem_filter.mp hi).2
    have h := signs i
    rcases (by omega : s i = 1 ∨ s i = -1) with e | e <;> simp [e]
  have bound : ∑ i ∈ A, b i ≤ ε := by
    calc
      _ ≤ ∑ _i ∈ A, δ := sum_le_sum fun i _ => (box i).2
      _ = (A.card : ℝ) * δ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ c * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) hd
      _ ≤ ε := small
  have eq : ∑ i ∈ A, (b i * (s i : ℝ)) • realGain (readings W f i) =
      (L : ℝ) • realGain p := by
    rw [← read]
    apply sum_subset (subset_univ A)
    intro i hi hn
    have e : s i = 0 := by_contra fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    simp [e]
  obtain ⟨D,u,sub,ind,pos,cost,gain⟩ := compress _ hs b (fun i _ => (box i).1) eq
  exact on_independent test hz part signs sub ind pos (cost.trans bound) gain

end GroupOptimization.GeneralDeltaIP.Paper.S7
