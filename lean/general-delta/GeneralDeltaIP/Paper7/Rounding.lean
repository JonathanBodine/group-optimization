import GeneralDeltaIP.Paper7.RoundTransfer
import GeneralDeltaIP.Paper7.CopyLocal
import GeneralDeltaIP.ClassReduction.Signed

/-! # Theorem 7.6, binary rounding and signed-copy splitting

We run the longest-partition argument on a binary expansion of each
signed word. A column receives one inactive copy if the word is zero
there. The local correction uses at most r independent gains.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix Finset

private theorem binary_cuts (r L : ℕ) {ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), SectionTest T W ε L → WordCuts T W B := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / (ε/2))
  let Q := q + 3
  have hQ : 2 < Q := by unfold Q; omega
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hs : 1 / (Q : ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ hQ',mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp
      (hq.le.trans (by exact_mod_cast (show q ≤ Q by unfold Q; omega)))
  let M := L * Q * (Q + 1)
  have hM : 0 < M := by unfold M; positivity
  let K := M ^ r
  let δ := ε / ((K : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have small : (K : ℝ) * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨B,hB,cut⟩ := Partition.cut_threshold K L hL δ hd
  refine ⟨B,hB,?_⟩
  intro N h T W test z p a n hz ht hp hw large
  have nz : z ≠ 0 := by
    intro eq
    have h := congrArg (fun y => a ⬝ᵥ y) hw
    simp only [eq,mulVec_zero,dotProduct_zero,dotProduct_smul,hp,smul_eq_mul,mul_one] at h
    omega
  obtain ⟨m,f,hf,low⟩ := optimal_parts T W z hz ht nz
  have pair : OnParts T W f 2 L (ε/2) :=
    test.parts hz hf (by positivity) (by push_cast; linarith)
  have size := mod_count hM _ (Exchange.distinct hz hf.toPartition low pair hL hQ hs)
  exact cut hf.toPartition size (test.parts hz hf hd.le small) p n hw large

open GroupOptimization.GeneralDeltaIP.Lattice Gain.SignedCopies

theorem copySplitting : CopySplitting := by
  intro r d ε L _ _ hε _ hL
  obtain ⟨B,hB,cut⟩ := binary_cuts r L hL hε
  refine ⟨B,hB,?_⟩
  intro N h T W _ test
  apply (cutEquivalence T W hB).mp
  intro u p q n ht hp hw large
  let σ := fun i => direction (u i)
  let w := fun i => (u i).natAbs
  let z := Bits.expand w (fun i => (w i : ℤ))
  have sign : ∀ i, |σ i| = 1 := fun i => SignedCopies.unit _
  have binary (i) : z i = 0 ∨ z i = 1 := by
    unfold z Bits.expand
    split <;> simp
  have recover : (fun i => σ i * Bits.collect w z i) = u := by
    have he : Bits.collect w z = fun i => (w i : ℤ) :=
      Bits.collect_expand (fun _ => ⟨by positivity, le_rfl⟩)
    rw [he]
    exact funext fun i => restore (u i)
  have localTest : SectionTest ((signedCols T σ).submatrix id (Bits.label w))
      ((signedCols W σ).submatrix id (Bits.label w)) ε L :=
    test _ (Bits.label_surjective w) (σ ∘ Bits.label w) (fun j => sign _)
  obtain ⟨y,j,hj,hjn,ker,gain,sub⟩ := cut _ _ localTest z p q n binary
    (by rw [Bits.mulVec,signedCols_mul,recover,ht]) hp
    (by rw [Bits.mulVec,signedCols_mul,recover,hw]) large
  rw [Bits.mulVec,signedCols_mul] at ker gain
  refine ⟨_,j,hj,hjn,ker,gain,?_⟩
  have allowed := Bits.allowed_iff (w := w) (y := y) |>.mpr (fun i =>
    ⟨(sub i).1, (sub i).2.trans (Bits.expand_bounds (w := w)
      (x := fun i => (w i : ℤ)) (fun _ => le_rfl) i).2⟩)
  exact fun i => conform (Bits.count_bounds allowed i)

theorem roundingAndSplitting : RoundingAndSplitting :=
  ⟨sectionRounding,generalSplitting,copySplitting⟩

end GroupOptimization.GeneralDeltaIP.Paper.S7
