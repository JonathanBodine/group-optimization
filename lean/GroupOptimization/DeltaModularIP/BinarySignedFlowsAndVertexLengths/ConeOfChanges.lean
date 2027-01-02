import GroupOptimization.DeltaModularIP.BinarySignedFlowsAndVertexLengths.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

open SignedFlows
open Filter Topology Finset
open Shared.Flow

private theorem coneOfChanges_aux_clear {I : Type} [Fintype I] (z : I → ℚ) :
    ∃ (d : ℚ) (v : I → ℤ), 0 < d ∧ ∀ i, (v i : ℚ) = d * z i := by
  let D := ∏ i, (z i).den
  have hd : 0 < D := prod_pos fun i _ ↦ (z i).den_pos
  choose t ht using fun i ↦ show (z i).den ∣ D from dvd_prod_of_mem _ (mem_univ i)
  refine ⟨D, fun i ↦ (t i : ℤ) * (z i).num, by exact_mod_cast hd, fun i ↦ ?_⟩
  rw [ht i]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem coneOfChanges_aux_finite (H : SignedGraph (Fin n) (Fin m)) (y : Fin m → ℤ) :
    Set.Finite {z | Change H y z} := by
  refine (Set.finite_range (indicator (m := m))).subset fun z hz ↦ ?_
  refine ⟨univ.filter fun i ↦ z i = 1, ?_⟩
  funext i
  rcases hz.1 i with h|h <;> simp [indicator,h]

private theorem coneOfChanges_aux_price (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (y : Fin m → ℤ) (z c : Fin m → ℚ) (hz : 0 ≤ z)
    (he : ∀ v, ∑ i, ((changedIncidence H y v i : ℤ) : ℚ) * z i = 0)
    (hc : ∀ X, ∀ e ∈ cut H X, 2 * z e ≤ ∑ i ∈ cut H X, z i)
    (hp : ∀ x, Change H y x → 0 ≤ ∑ i, c i * (x i : ℚ)) :
    0 ≤ c ⬝ᵥ z := by
  obtain ⟨d,v,hd,hv⟩ := coneOfChanges_aux_clear z
  obtain ⟨a,w,ha,hw⟩ := coneOfChanges_aux_clear c
  let f := coneOfChanges_aux_darts H hH y
  have ok : Cone.Feasible f v := by
    refine ⟨fun i ↦ ?_, ?_, fun X e hit ↦ ?_⟩
    · exact_mod_cast (show (0 : ℚ) ≤ v i by rw [hv]; exact mul_nonneg hd.le (hz i))
    · rw [coneOfChanges_aux_flux]
      funext u
      change ∑ i, changedIncidence H y u i * v i = 0
      apply Int.cast_injective (α := ℚ)
      push_cast
      simp_rw [hv, mul_left_comm (↑(changedIncidence H y u _) : ℚ) d]
      rw [← mul_sum, he, mul_zero]
    · rw [coneOfChanges_aux_load]
      have h := mul_le_mul_of_nonneg_left (hc X e (mem_filter.mpr ⟨mem_univ _,hit⟩)) hd.le
      apply (Int.cast_le (R := ℚ)).mp
      push_cast
      simp_rw [hv]
      rw [← mul_sum,mul_left_comm]
      exact h
  have h : 0 ≤ w ⬝ᵥ v := by
    refine Cone.cutCone f v w ok fun x _ bx fx ↦ ?_
    rw [coneOfChanges_aux_flux] at fx
    apply (Int.cast_le (R := ℚ)).mp
    simp only [dotProduct,Int.cast_zero,Int.cast_sum,Int.cast_mul,hw,mul_assoc,← mul_sum]
    exact mul_nonneg ha.le (hp x ⟨bx,fx⟩)
  have hh := (Int.cast_le (R := ℚ)).mpr h
  simp only [dotProduct,Int.cast_zero,Int.cast_sum,Int.cast_mul,hw,hv,
    mul_mul_mul_comm a _ d,← mul_sum] at hh
  exact nonneg_of_mul_nonneg_right hh (mul_pos ha hd)

private theorem coneOfChanges_aux_real (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (y : Fin m → ℤ) (z c : Fin m → ℝ) (hz : z ∈ K H y)
    (hp : ∀ x, Change H y x → 0 ≤ ∑ i, c i * (x i : ℝ)) :
    0 ≤ c ⬝ᵥ z := by
  obtain ⟨T,hT⟩ := coneOfChanges_aux_approx
  have nn {x : ℝ} (h : 0 ≤ x) : ∀ᶠ k in atTop, 0 ≤ T k x := by
    rcases h.eq_or_lt with h|h
    · simp [← h]
    simpa using (hT x).eventually_const_le h
  have int (k : ℕ) (a : ℤ) (b : ℝ) : T k (a * b) = a * T k b := by
    simpa using map_zsmul (T k) a b
  have pos : ∀ᶠ k in atTop, ∀ i, 0 ≤ T k (z i) :=
    eventually_all.mpr fun i ↦ nn (hz.1 i)
  have cuts : ∀ᶠ k in atTop, ∀ X e, e ∈ cut H X → 0 ≤ T k (q H X e z) := by
    refine eventually_all.mpr fun X ↦ eventually_all.mpr fun e ↦ ?_
    by_cases he : e ∈ cut H X
    · exact (nn (hz.2.2 X e he)).mono fun k h _ ↦ h
    simp [he]
  have price : ∀ᶠ k in atTop, ∀ x, Change H y x → 0 ≤ T k (∑ i, c i * (x i : ℝ)) :=
    (eventually_all_finite (coneOfChanges_aux_finite H y)).mpr fun x hx ↦ nn (hp x hx)
  refine ge_of_tendsto (f := fun k ↦ ∑ i, (T k (c i) : ℝ) * T k (z i))
    (tendsto_finsetSum _ fun i _ ↦ (hT _).mul (hT _)) ?_
  filter_upwards [pos,cuts,price] with k h1 h2 h3
  suffices 0 ≤ (fun i ↦ T k (c i)) ⬝ᵥ (fun i ↦ T k (z i)) by
    unfold dotProduct at this
    exact_mod_cast this
  refine coneOfChanges_aux_price H hH y _ _ h1 (fun v ↦ ?_) (fun X e he ↦ ?_) (fun x hx ↦ ?_)
  · have h := congrArg (T k) (congrFun hz.2.1 v)
    simpa only [mulVec,dotProduct,map_apply,Int.coe_castRingHom,map_sum,int,Pi.zero_apply,
      map_zero] using h
  · have t := h2 X e he
    simpa only [q, two_mul, map_sub, map_sum, map_add, sub_nonneg] using t
  · have t := h3 x hx
    rw [map_sum] at t
    simpa only [mul_comm (c _) (↑(x _) : ℝ),int,mul_comm (↑(x _) : ℚ)] using t

private theorem coneOfChanges_aux_closed (H : SignedGraph (Fin n) (Fin m)) (y : Fin m → ℤ)
    (z : Fin m → ℝ) (hz : z ∈ K H y) (w : Fin m → ℝ) (hw : w ∈ K H y)
    (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : 0 ≤ b) : a • z + b • w ∈ K H y := by
  refine ⟨add_nonneg (smul_nonneg ha hz.1) (smul_nonneg hb hw.1), ?_, fun X e he ↦ ?_⟩
  · rw [mulVec_add,mulVec_smul,mulVec_smul,hz.2.1,hw.2.1,smul_zero,smul_zero,add_zero]
  · have hz' := mul_nonneg ha (hz.2.2 X e he)
    have hw' := mul_nonneg hb (hw.2.2 X e he)
    simp only [q,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum] at *
    linarith

/-- Lemma M.1 (The cone of changes). At a feasible y the vectors satisfying the
nonnegativity, kernel and cut constraints are exactly the nonnegative real
combinations of changes at y. -/
theorem coneOfChanges {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (b : Fin n → ℤ) (y : Fin m → ℤ) (hy : Feasible H b y) :
    K H y = (PointedCone.hull ℝ {x : Fin m → ℝ |
      ∃ z, Change H y z ∧ x = fun e ↦ (z e : ℝ)} : Set (Fin m → ℝ)) := by
  clear hy
  let S := {x : Fin m → ℝ | ∃ z, Change H y z ∧ x = fun e ↦ (z e : ℝ)}
  have fin : S.Finite := by
    refine ((coneOfChanges_aux_finite H y).image (fun z i ↦ (z i : ℝ))).subset ?_
    rintro x ⟨z,hz,rfl⟩
    exact ⟨z,hz,rfl⟩
  have zero : (0 : Fin m → ℝ) ∈ S :=
    ⟨0, ⟨fun i ↦ .inl rfl, mulVec_zero _⟩, by ext; simp⟩
  have sub : S ⊆ K H y := by
    rintro x ⟨z,hz,rfl⟩
    exact coneOfChanges_aux_valid H hH y z hz
  refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
  · let d := (∑ i, z i) + 1
    have hd : 0 < d := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ ↦ hz.1 i) one_pos
    apply (PointedCone.smul_mem_iff (PointedCone.hull ℝ S) (inv_pos.mpr hd)).mp
    apply convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ S).convex
    by_contra h
    obtain ⟨f,u,lt,gt⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
      (fin.isClosed_convexHull ℝ) h
    have u0 : u < 0 := by simpa using gt _ (subset_convexHull ℝ S zero)
    let c := fun i ↦ f (Pi.basisFun ℝ (Fin m) i) - u
    have price (x : Fin m → ℝ) : c ⬝ᵥ x = f x - u * ∑ i, x i := by
      have he := congrArg f ((Pi.basisFun ℝ (Fin m)).sum_repr x)
      simp only [Pi.basisFun_repr,map_sum,map_smul,smul_eq_mul] at he
      simp only [c,dotProduct,sub_mul,sum_sub_distrib,← mul_sum,← he]
      simp only [mul_comm]
    have hcz : 0 ≤ c ⬝ᵥ z := by
      apply coneOfChanges_aux_real H hH y z c hz
      intro x hx
      by_cases h0 : x = 0
      · simp [h0]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp h0
      have one : x j = 1 := (hx.1 j).resolve_left hj
      have tot : 1 ≤ ∑ i, (x i : ℝ) := by
        simpa [one] using single_le_sum (f := fun i ↦ (x i : ℝ))
          (fun i _ ↦ (coneOfChanges_aux_valid H hH y x hx).1 i) (mem_univ j)
      have h' := gt _ (subset_convexHull ℝ S
        (show (fun i ↦ (x i : ℝ)) ∈ S from ⟨x,hx,rfl⟩))
      rw [← dotProduct,price]
      exact sub_nonneg.mpr (le_trans (by nlinarith : u * (∑ i, (x i : ℝ)) ≤ u) h'.le)
    rw [price] at hcz
    rw [map_smul,smul_eq_mul,inv_mul_lt_iff₀ hd] at lt
    unfold d at lt
    linarith
  · let D := PointedCone.ofConeComb (K H y) ⟨0,sub zero⟩ (coneOfChanges_aux_closed H y)
    exact (show PointedCone.hull ℝ S ≤ D from Submodule.span_le.mpr sub)

end GroupOptimization.DeltaModularIP
end
