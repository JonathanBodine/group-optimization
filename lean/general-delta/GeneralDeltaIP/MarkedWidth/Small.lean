import GeneralDeltaIP.ThinPacking.Obstruction
import GeneralDeltaIP.ThinLift.Transfer
import GeneralDeltaIP.MarkedCircuit.Results
import GeneralDeltaIP.MarkedWidth.Cover

/-!
# An integral gain with a nonzero mark rules out cheap covers

Minimize the nonnegative cover cost on the fibre. After scaling
by d! we have a nonnegative integral point, and the prime is larger
than d. A marked circuit below the new point contradicts the cover.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

variable {N h r d p b : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℝ} {v : Fin r → ℤ}

private theorem cheap_scaled (s : BoundedStack T W d)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (((b : ℝ) + 1) * d.factorial))
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = realGain v)
    {c : Fin N → ℝ} (hc : ∀ i, 0 ≤ c i) (sum : (∑ i, c i) ≤ (b : ℝ)) :
    ∃ z : Fin N → ℤ, 0 ≤ z ∧ T *ᵥ z = 0 ∧ W *ᵥ z = (d.factorial : ℤ) • v ∧
      c ⬝ᵥ realGain z < 1 := by
  have stacked := stacked_reading (L := 1) (p := v) ht (by simpa using hw)
  obtain ⟨y,he,sign,price,den⟩ := absolute_preimage s.minors x c _ hc stacked
  obtain ⟨yt,yw⟩ := split_reading he
  simp only [Nat.cast_one,one_smul] at yw
  have pos (i) := (sign i).1 (box i).1
  choose z hz using den
  have eq : realGain z = (d.factorial : ℝ) • y := funext fun i ↦ (hz i).symm
  refine ⟨z,fun i ↦ ?_,?_,?_,?_⟩
  · have ge := (mul_nonneg (Nat.cast_nonneg (α := ℝ) d.factorial) (pos i)).trans_eq (hz i)
    exact_mod_cast ge
  · have e := real_image T z
    rw [eq,mulVec_smul,yt,smul_zero] at e
    simpa [realGain,funext_iff] using e.symm
  · have e := real_image W z
    rw [eq,mulVec_smul,yw] at e
    ext i
    have hi := (congrFun e i).symm
    simp only [realGain,Pi.smul_apply,smul_eq_mul] at hi ⊢
    exact_mod_cast hi
  rw [eq,dotProduct_smul,smul_eq_mul]
  have ep : c ⬝ᵥ y = ∑ i, c i * |y i| :=
    sum_congr rfl (fun i _ ↦ by rw [abs_of_nonneg (pos i)])
  rw [ep]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left price (by positivity)) (cover_bound hc sum box)

theorem marked_small (s : BoundedStack T W d) (hp : p.Prime) (hd : d < p)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / (((b : ℝ) + 1) * d.factorial))
    (ht : realMatrix T *ᵥ x = 0) (hw : realMatrix W *ᵥ x = realGain v)
    {a : Fin r → ℤ} (mark : ¬ ((p : ℤ) ∣ a ⬝ᵥ v)) :
    ¬ Packed (Marked T (a ᵥ* W) p) b := by
  intro pack
  obtain ⟨c,hc,sum,hit⟩ := marked_cover pack
  obtain ⟨z,pos,ker,gain,cheap⟩ := cheap_scaled s box ht hw hc sum
  have nz : ¬ ((p : ℤ) ∣ (a ᵥ* W) ⬝ᵥ z) := by
    rw [← dotProduct_mulVec,gain,dotProduct_smul,smul_eq_mul]
    intro h
    have dvd := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_right mark
    exact hd.not_ge (hp.dvd_factorial.mp (Int.natCast_dvd_natCast.mp dvd))
  obtain ⟨y,hy,hm,le⟩ := marked_subcircuit s.tu s.full _ p z pos ker nz
  apply cheap.not_ge
  refine (hit y ⟨hy,hm⟩).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hc i))
  change (y i : ℝ) ≤ z i
  exact_mod_cast le i

end GroupOptimization.GeneralDeltaIP.Gain
