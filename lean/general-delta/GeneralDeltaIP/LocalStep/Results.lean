import GeneralDeltaIP.LocalStep.Coordinates
import GeneralDeltaIP.LiftOrient.Results
import GeneralDeltaIP.ThinLift.Results

/-! # Local signed rounding from rank loss on bounded unions

Find the deletion set using the unsigned partition. A simultaneous
column sign change preserves the rank loss and turns the signed lift
into a small nonnegative lift. Undo the sign change after rounding.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset SignedCopies

namespace LocalStep

variable {N h m r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

theorem weighted_reading (A : Matrix (Fin r) (Fin N) ℤ)
    (f : Fin m → Fin N → ℤ) (s : Fin m → ℤ) (b : Fin m → ℝ) :
    realMatrix A *ᵥ weighted f s b =
      ∑ i, (b i * (s i : ℝ)) • realGain (readings A f i) := by
  rw [weighted,mulVec_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_smul]
  exact congrArg ((b i * (s i : ℝ)) • ·)
    (funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec A (f i) j).symm)

theorem weighted_kernel (part : Partition T z f) (s : Fin m → ℤ) (b : Fin m → ℝ) :
    realMatrix T *ᵥ weighted f s b = 0 := by
  rw [weighted_reading]
  refine sum_eq_zero fun i _ ↦ ?_
  have hz : realGain (readings T f i) = 0 := by
    rw [readings,part.ker i]
    ext
    simp [realGain]
  rw [hz,smul_zero]

end LocalStep

open LocalStep

theorem localStep : LocalStep := by
  intro a d lower thin c
  obtain ⟨k,loss⟩ := thin c
  obtain ⟨ε,L,hε,hL,round⟩ := thinReduction a d k lower
  refine ⟨ε,L,hε,hL,?_⟩
  intro N h r T W hr stack z hz ht m f part s b p hs hc hb he
  let F := unionSupport f (active s)
  let x := weighted f s b
  let σ := fun j ↦ direction (SignedUnion f s j)
  have units : ∀ j, |σ j| = 1 := fun _ ↦ SignedCopies.unit _
  have coord := fun {j} (hj : j ∈ F) ↦ coordinate part.toPartition hz hs hb hj
  have off : On F x := supported f s b
  have supp : On F (fun j ↦ |x j|) := fun j hj ↦ abs_eq_zero.mpr (off j hj)
  have box (j) : 0 ≤ |x j| ∧ |x j| ≤ ε := by
    refine ⟨abs_nonneg _,?_⟩
    by_cases hj : j ∈ F
    · exact (coord hj).2.1
    rw [off j hj,abs_zero]
    exact hε.le
  have restore : (fun j ↦ (σ j : ℝ) * |x j|) = x := by
    funext j
    by_cases hj : j ∈ F
    · exact (coord hj).2.2
    rw [off j hj,abs_zero,mul_zero]
  obtain ⟨S,size,rank⟩ := loss T W hr stack z hz ht f part (active s) hc
  have rank' : gainRank (orient T σ) (orient W σ) (F \ S) ≤ a := by
    rw [gainRank_orient T W units]
    exact rank
  obtain ⟨y,hy,word,yt,yw⟩ := round _ _ (stack.reorient units) F S size rank'
    (fun j ↦ |x j|) p supp box
    (by rw [real_orient_mul,restore]; exact weighted_kernel part.toPartition s b)
    (by rw [real_orient_mul,restore]; exact (weighted_reading W f s b).trans he)
  rw [orient_mul] at yt yw
  refine ⟨_,yt,yw,fun j ↦ conform ?_⟩
  rw [Int.natCast_natAbs]
  by_cases hj : j ∈ F
  · rw [(coord hj).1]
    have := word j
    omega
  rw [hy j (fun h ↦ hj (mem_sdiff.mp h).1)]
  exact ⟨le_rfl,abs_nonneg _⟩

end GroupOptimization.GeneralDeltaIP.Gain
