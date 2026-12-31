import GeneralDeltaChallenges.Augment
import GeneralDeltaIP.Splitting.Coordinates

/-! # Extending the private basis by one label

A binary word outside the private space, cleared on the private basis,
exhibits a new pivot. The odd-minor criterion and the cap-one chart lift it
to an integral residual row with a unit at that pivot.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Augment

open Matrix Module Saturation Cap Splitting

variable {ι : Type} [Fintype ι] {n : ℕ} {J : Fin n → ι}
  {S P : Submodule ℚ (ι → ℚ)}

private theorem extra_pivot (hJ : CoordinateBasis S J) (hs : AtMost S 1)
    (h : S ≤ P) (hd : finrank ℚ P = finrank ℚ S + 1) :
    ∃ e : ι, (modTwo P).map (LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.cons e J)) = ⊤ := by
  have hne : ¬ modTwo P ≤ modTwo S := by
    intro hl
    have hn := Submodule.finrank_mono hl
    rw [finrank_modTwo, finrank_modTwo, hd] at hn
    omega
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hne
  have ho := (hJ.bijective hs).2.2
  obtain ⟨y, hy⟩ := ho (fun i => x (J i))
  let z := x - y.val
  have hz : z ∈ modTwo P := (modTwo P).sub_mem hx (modTwo_mono h y.property)
  have hj (i) : z (J i) = 0 := sub_eq_zero.mpr (congrFun hy i).symm
  have nz : z ≠ 0 := fun he => hn ((sub_eq_zero.mp he).symm ▸ y.property)
  obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := Function.ne_iff.mp nz
  refine ⟨e, eq_top_iff.mpr ?_⟩
  intro v _
  obtain ⟨u, hu⟩ := ho (fun i => v i.succ)
  let c := (v 0 - u.val e) / z e
  refine ⟨u.val + c • z, (modTwo P).add_mem (modTwo_mono h u.property)
    ((modTwo P).smul_mem c hz), ?_⟩
  funext i
  change (u.val + c • z) ((Fin.cons e J : Fin (n+1) → ι) i) = v i
  cases i using Fin.cases with
  | zero => simp [c, div_mul_cancel₀ _ he]
  | succ i =>
    have hu' : u.val (J i) = v i.succ := congrFun hu i
    simp [hj, hu']

theorem residual_row (hJ : CoordinateBasis S J) (hs : AtMost S 1)
    (hp : AtMost P 1) (h : S ≤ P) (hd : finrank ℚ P = finrank ℚ S + 1) :
    ∃ (w : ι → ℤ) (e : ι), (fun j => (w j : ℚ)) ∈ P ∧ w e = 1 ∧
      ∀ i, w (J i) = 0 := by
  obtain ⟨e, he⟩ := extra_pivot hJ hs h hd
  obtain ⟨_, hA, _⟩ := hJ
  obtain ⟨r, B, hB, hb⟩ := hp
  have hr : r = n + 1 := by rw [← hB.dim, hd, hA.dim]
  subst r
  have hn := (odd_normalized_iff_binary_basis hB (Fin.cons e J)).mpr he
  have hm := (normalized_ne_zero_iff B (Fin.cons e J)).mp
    (show normalized B (Fin.cons e J) ≠ 0 from fun heq => hn (heq.symm ▸ dvd_zero _))
  obtain ⟨T, ht, hi, hm'⟩ := exists_rational_tu_chart hB ⟨_, B, hB, hb⟩ hm
  obtain ⟨C, _, hc⟩ := integral_of_rational_tu ht
  subst T
  refine ⟨C 0, e, hm' 0, ?_, ?_⟩
  · apply Int.cast_injective (α := ℚ)
    simpa using congrArg (fun M => M 0 0) hi
  · intro i
    apply Int.cast_injective (α := ℚ)
    simpa [Matrix.one_apply, Ne.symm (Fin.succ_ne_zero i)] using
      congrArg (fun M => M 0 i.succ) hi

end GroupOptimization.GeneralDeltaIP.Augment
