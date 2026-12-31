import GeneralDeltaChallenges.Splitting
import GeneralDeltaIP.Saturation.Regular

/-! # Clearing arbitrary private coordinates in a cap-one space -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Splitting

open Module Matrix Saturation Cap

variable {ι : Type} [Fintype ι] {n : ℕ} {J : Fin n → ι}
  {L : Submodule ℚ (ι → ℚ)}

private theorem injective_of_onto {K : Type} [Field K] (U : Submodule K (ι → K))
    (hd : finrank K U = n)
    (hs : Function.Surjective (fun x : U => fun i => x.val (J i))) :
    Function.Injective (fun x : U => fun i => x.val (J i)) := by
  let f := (LinearMap.funLeft K K J).comp U.subtype
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f)
    (by rw [hd, finrank_pi, Fintype.card_fin])).mpr hs

/-- Every assignment on the chosen basis has one integral extension.
The same evaluation is bijective on the saturated binary space. -/
theorem CoordinateBasis.bijective (hJ : CoordinateBasis L J) (hc : AtMost L 1) :
    Function.Bijective (fun x : integralPoints L => fun i => x.val (J i)) ∧
    Function.Bijective (fun x : modTwo L => fun i => x.val (J i)) := by
  obtain ⟨A, hA, hm⟩ := hJ
  obtain ⟨T, ht, he, hr⟩ := exists_rational_tu_chart hA hc hm
  have heval (i j : Fin n) : T i (J j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M => M i j) he
  have hinj : Function.Injective (fun x : L => fun i => x.val (J i)) := by
    apply injective_of_onto L hA.dim
    intro v
    refine ⟨⟨∑ i, v i • T.row i, L.sum_mem fun i _ => L.smul_mem _ (hr i)⟩, ?_⟩
    funext j
    change (∑ i, v i • T.row i) (J j) = v j
    simp [Finset.sum_apply, heval]
  obtain ⟨B, _, hb⟩ := integral_of_rational_tu ht
  have heval' (i j : Fin n) : B i (J j) = if i = j then 1 else 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa [← hb] using heval i j
  have hs : Function.Surjective (fun x : integralPoints L => fun i => x.val (J i)) := by
    have hB (i : Fin n) : B.row i ∈ integralPoints L := by
      rw [← hb] at hr
      exact hr i
    intro v
    refine ⟨⟨∑ i, v i • B.row i,
      (integralPoints L).sum_mem fun i _ => (integralPoints L).smul_mem _ (hB i)⟩, ?_⟩
    funext j
    change (∑ i, v i • B.row i) (J j) = v j
    simp [Finset.sum_apply, heval']
  have hs₂ : Function.Surjective (fun x : modTwo L => fun i => x.val (J i)) := by
    intro v
    choose z hz using fun i => ZMod.intCast_surjective (v i)
    obtain ⟨x, hx⟩ := hs z
    exact ⟨reduce L x, funext fun i => (congrArg (Int.cast : ℤ → ZMod 2)
      (congrFun hx i)).trans (hz i)⟩
  refine ⟨⟨?_, hs⟩, injective_of_onto _ ((finrank_modTwo L).trans hA.dim) hs₂, hs₂⟩
  intro x y h
  apply toRational_injective L
  apply hinj
  funext i
  exact congrArg (Int.cast : ℤ → ℚ) (congrFun h i)

end GroupOptimization.GeneralDeltaIP.Splitting
