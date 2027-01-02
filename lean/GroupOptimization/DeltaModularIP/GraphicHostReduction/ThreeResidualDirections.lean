import GroupOptimization.DeltaModularIP.GraphicHostReduction.PrivateBasesAndResidualsHelpers
import GroupOptimization.DeltaModularIP.GraphicHostReduction.ThreeResidualDirectionsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Shared.PortSign Shared.PortMinor
open private Shared.PortSign.DetectionProof.propagate from GroupOptimization.DeltaModularIP.Shared.PortSign.PortRigidity

/-- When atoms have only two possible output lines, propagation along overlapping
supports gives a partition on which the two output lines are separate. -/
private theorem threeResidualDirections_aux_partition {ι : Type} [Fintype ι]
    (K U V : RationalSpace ι) (cover : ∀ x, atom K x → x ∈ U ∨ x ∈ V) :
    ∃ S : Set ι, (∀ x ∈ K, clip S x ∈ U) ∧ ∀ x ∈ K, clip Sᶜ x ∈ V := by
  let S := {i | ∃ a, atom K a ∧ a ∉ V ∧ i ∈ Function.support a}
  let R := U.comap (clip S) ⊓ V.comap (clip Sᶜ)
  suffices h : K ≤ R from ⟨S,fun _ hx ↦ (h hx).1,fun _ hx ↦ (h hx).2⟩
  apply DetectionProof.of_atoms
  intro b hb
  have split (a : ι → ℚ) (h : Function.support a ⊆ S) (hu : a ∈ U) : a ∈ R := by
    have left : clip S a = a := by
      funext i
      by_cases hi : i ∈ S
      · exact Set.indicator_of_mem hi _
      exact (Set.indicator_of_notMem hi _).trans
        (not_not.mp (fun n ↦ hi (h n)) : a i = 0).symm
    have right : clip Sᶜ a = 0 := by
      funext i
      by_cases hi : i ∈ S
      · exact Set.indicator_of_notMem (show i ∉ Sᶜ from not_not.mpr hi) _
      exact (Set.indicator_of_mem (show i ∈ Sᶜ from hi) a).trans (not_not.mp fun n ↦ hi (h n))
    exact ⟨show clip S a ∈ U by rwa [left],show clip Sᶜ a ∈ V by rw [right]; exact V.zero_mem⟩
  by_cases meet : (Function.support b ∩ S).Nonempty
  · obtain ⟨i,ib,a,ha,na,ia⟩ := meet
    exact Shared.PortSign.DetectionProof.propagate (H := V)
      (fun x hx nx ↦ split x (fun _ h ↦ ⟨x,hx,nx,h⟩) ((cover x hx).resolve_right nx))
      hb ⟨a,ha,na,i,ia,ib⟩
  have zero (i) (hi : i ∈ S) : b i = 0 := not_not.mp fun n ↦ meet ⟨i,n,hi⟩
  have bv : b ∈ V := by
    by_contra nv
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb.2.1
    exact hi (zero i ⟨b,hb,nv,hi⟩)
  have left : clip S b = 0 := by
    ext i
    by_cases h : i ∈ S <;> simp [clip,h,show i ∈ S → b i = 0 from zero i]
  have right : clip Sᶜ b = b := by
    ext i
    by_cases h : i ∈ S
    · simp [clip,h,zero i h]
    · simp [clip,h]
  exact ⟨show clip S b ∈ U by rw [left]; exact U.zero_mem,show clip Sᶜ b ∈ V by rwa [right]⟩

variable {m : ℕ} {H : Host m} {X : Finset (Fin H.h)} (D : Coordinates H X 2) (Z : Side)

private theorem threeResidualDirections_aux_atom (x)
    (hx : atom (dependencies (D.privateMatrix Z)) x) :
    ∃ u ∈ D.residuals Z, ∃ a : ℚ, threeResidualDirections_aux_cols H X Z *ᵥ x = a • u := by
  let P := D.privateMatrix Z
  let A := threeResidualDirections_aux_cols H X Z
  have full : LinearIndependent ℚ P.row := by
    have li : LinearIndependent ℚ (P.submatrix id (privateBasesAndResiduals_aux_indices D Z)).row := by
      unfold P
      rw [privateBasesAndResiduals_aux_id,linearIndependent_row_iff_isUnit]
      exact isUnit_one
    exact LinearIndependent.of_comp (read ℚ (privateBasesAndResiduals_aux_indices D Z)) li
  obtain ⟨j,nj⟩ := Function.ne_iff.mp hx.2.1
  change x j ≠ 0 at nj
  obtain ⟨I,hi,onb⟩ := extend P full _ (hx.scale (inv_ne_zero nj)) j (inv_mul_cancel₀ nj)
  have li : LinearIndependent ℚ (P.col ∘ I) :=
    linearIndependent_col_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hi))
  let B : D.PrivateBasis Z := ⟨⟨I,li.injective.of_comp⟩,hi⟩
  have he := (Shared.PortMinor.clear P A I hi).2.2 j _
    (hx.scale (inv_ne_zero nj)).1 onb
  have eq : B.ρ j = (Shared.Schur.residual P A I).col j := by
    rw [privateBasesAndResiduals_aux_rho,Shared.Schur.residual]
    change _ = A.col j - (A.submatrix id I * (P.submatrix id I)⁻¹ * P).col j
    rw [col_mul_eq_mulVec_col,← mulVec_mulVec]
    rfl
  refine ⟨B.ρ j,⟨B,j,rfl⟩,x j,?_⟩
  rw [eq,he,mulVec_smul,smul_inv_smul₀ nj]

private def threeResidualDirections_aux_shore {h : ℕ} (L : Finset (Fin h)) (S : Set ↥L) :=
  (Subtype.val '' S).toFinset

private theorem threeResidualDirections_aux_cover {h : ℕ} (L : Finset (Fin h)) (S : Set ↥L) :
    threeResidualDirections_aux_shore L S ∪ threeResidualDirections_aux_shore L Sᶜ = L := by
  ext i
  simp only [threeResidualDirections_aux_shore,Finset.mem_union,Set.mem_toFinset,Set.mem_image]
  constructor
  · rintro (⟨j,_,rfl⟩|⟨j,_,rfl⟩) <;> exact j.property
  intro hi
  by_cases h : (⟨i,hi⟩ : ↥L) ∈ S
  · exact Or.inl ⟨_,h,rfl⟩
  exact Or.inr ⟨⟨i,hi⟩,h,rfl⟩

private theorem threeResidualDirections_aux_private (x) :
    D.part Z (threeResidualDirections_aux_cols H X Z *ᵥ x) = D.privateMatrix Z *ᵥ x := by
  let A := threeResidualDirections_aux_cols H X Z
  let Q := (overQ D.Q)⁻¹
  let f := fun i ↦ D.pos (.inl ⟨Z,i⟩)
  have eq : D.privateMatrix Z = (Q * A).submatrix f id := by
    ext i j
    exact (congrFun (col_mul_eq_mulVec_col (M := Q) (N := A) (i := j)) (f i)).symm
  rw [eq]
  unfold Coordinates.part
  rw [mulVec_mulVec]
  rfl

private theorem threeResidualDirections_aux_low
    (least : LeastSeparation H 2 X)
    (S : Set ↥(Z.labels X)) (U : RationalSpace (Fin H.d)) (dim : finrank ℚ U ≤ 1)
    (hu : ∀ x ∈ dependencies (D.privateMatrix Z),
      threeResidualDirections_aux_cols H X Z *ᵥ clip S x ∈ U) :
    rankOf (overQ H.C) (threeResidualDirections_aux_shore (Z.labels X) S) ≤ 1 := by
  let L := Z.labels X
  let F := threeResidualDirections_aux_shore L S
  let A := threeResidualDirections_aux_cols H X Z
  let P := D.privateMatrix Z
  let C := overQ H.C
  have sub : F ⊆ L := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Set.mem_toFinset.mp hi
    exact j.property
  have right : 3 ≤ rankOf C Fᶜ := by
    have h : 3 ≤ rankOf C Lᶜ := by
      cases Z
      · exact least.2.1.2.2
      · simpa [L,Side.labels,C] using least.2.1.2.1
    exact h.trans (Submodule.finrank_mono (Submodule.span_mono
      (Set.image_mono (fun _ hi ↦ Finset.mem_compl.mpr fun hf ↦ Finset.mem_compl.mp hi (sub hf)))))
  have left : spanOf C F ≤ LinearMap.range (A.mulVecLin.comp (clip S)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨j,hj,rfl⟩ := Set.mem_toFinset.mp hi
    refine ⟨Pi.single j 1,?_⟩
    have eq : clip S (Pi.single j 1) = Pi.single j 1 := by
      ext k
      by_cases h : k = j
      · subst k; simp [clip,hj]
      simp [clip,h]
    rw [LinearMap.comp_apply,eq,mulVecLin_apply,mulVec_single_one]
    rfl
  have opp : spanOf C Fᶜ ≤ (LinearMap.range (P.mulVecLin.comp (clip Sᶜ))).comap
      (privateBasesAndResiduals_aux_part D Z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases h : i ∈ L
    · let j : ↥L := ⟨i,h⟩
      have hj : j ∈ Sᶜ := fun t ↦ Finset.mem_compl.mp hi (Set.mem_toFinset.mpr ⟨j,t,rfl⟩)
      refine ⟨Pi.single j 1,?_⟩
      have eq : clip Sᶜ (Pi.single j 1) = Pi.single j 1 := by
        ext k
        by_cases hk : k = j
        · subst k; exact Set.indicator_of_mem hj _
        simp [clip,hk]
      rw [LinearMap.comp_apply,eq,mulVecLin_apply,mulVec_single_one]
      rfl
    refine ⟨0,?_⟩
    rw [map_zero]
    symm
    have dim' : finrank ℚ (shared H X) = 2 := least.2.1.1
    cases Z with
    | X =>
      exact privateBasesAndResiduals_aux_other D dim' (show Side.Y ≠ .X by intro e; cases e)
        (privateBasesAndResiduals_aux_mem (Z := .Y) ⟨i,Finset.mem_compl.mpr h⟩)
    | Y =>
      exact privateBasesAndResiduals_aux_other D dim' (show Side.X ≠ .Y by intro e; cases e)
        (privateBasesAndResiduals_aux_mem (Z := .X) ⟨i,by simpa [L,Side.labels] using h⟩)
  have cross : spanOf C F ⊓ spanOf C Fᶜ ≤ U := by
    intro w hw
    obtain ⟨x,hx⟩ := left hw.1
    obtain ⟨y,hy⟩ := opp hw.2
    change A *ᵥ clip S x = w at hx
    change P *ᵥ clip Sᶜ y = D.part Z w at hy
    let z := clip S x - clip Sᶜ y
    have hz : z ∈ dependencies P := by
      change P *ᵥ z = 0
      rw [show z = _ from rfl,mulVec_sub,hy,← hx,threeResidualDirections_aux_private,sub_self]
    have eq : clip S z = clip S x := by
      ext i
      by_cases h : i ∈ S <;> simp [clip,z,h]
    rw [← hx,← eq]
    exact hu z hz
  have small := (Submodule.finrank_mono cross).trans dim
  by_contra! large
  have sm := Nat.succ_le_succ small
  exact least.2.2 _ (Nat.lt_succ_of_le small) F
    ⟨rfl,sm.trans large,sm.trans (le_trans (by decide : 2 ≤ 3) right)⟩

private theorem threeResidualDirections_aux_escape
    (least : LeastSeparation H 2 X) (u v : Fin H.d → ℚ) :
    ∃ w ∈ D.residuals Z, w ∉ Submodule.span ℚ {u} ∧ w ∉ Submodule.span ℚ {v} := by
  let U := Submodule.span ℚ {u}
  let V := Submodule.span ℚ {v}
  let A := threeResidualDirections_aux_cols H X Z
  let L := Z.labels X
  let C := overQ H.C
  by_contra! no
  have cover (x) (hx : atom (dependencies (D.privateMatrix Z)) x) :
      x ∈ U.comap A.mulVecLin ∨ x ∈ V.comap A.mulVecLin := by
    obtain ⟨w,hw,a,ha⟩ := threeResidualDirections_aux_atom D Z x hx
    change A *ᵥ x ∈ U ∨ A *ᵥ x ∈ V
    rw [ha]
    by_cases h : w ∈ U
    · exact Or.inl (U.smul_mem _ h)
    exact Or.inr (V.smul_mem _ (no w hw h))
  obtain ⟨S,hs,ht⟩ := threeResidualDirections_aux_partition _ _ _ cover
  have small (z : Fin H.d → ℚ) : finrank ℚ (Submodule.span ℚ {z}) ≤ 1 :=
    (finrank_span_le_ncard _ (Set.finite_singleton z)).trans_eq (Set.ncard_singleton z)
  have a := threeResidualDirections_aux_low D Z least S U (small u) hs
  have b := threeResidualDirections_aux_low D Z least Sᶜ V (small v) ht
  have big : 3 ≤ rankOf C L := by
    cases Z
    · exact least.2.1.2.1
    · exact least.2.1.2.2
  rw [← threeResidualDirections_aux_cover L S] at big
  let F := threeResidualDirections_aux_shore L S
  let G := threeResidualDirections_aux_shore L Sᶜ
  have eq : spanOf C (F ∪ G) = spanOf C F ⊔ spanOf C G := by
    rw [spanOf,Finset.coe_union,Set.image_union,Submodule.span_union]
    rfl
  change 3 ≤ finrank ℚ (spanOf C (F ∪ G)) at big
  rw [eq] at big
  change finrank ℚ (spanOf C F) ≤ 1 at a
  change finrank ℚ (spanOf C G) ≤ 1 at b
  have := Submodule.finrank_sup_add_finrank_inf_eq (spanOf C F) (spanOf C G)
  omega

private theorem threeResidualDirections_aux_avoid {d : ℕ} {u v : Fin d → ℚ}
    (h : v ∉ Submodule.span ℚ {u}) : ¬ Parallel v u ∧ ¬ Parallel u v := by
  constructor
  · rintro ⟨_,_,a,e⟩
    exact h (Submodule.mem_span_singleton.mpr ⟨a,e.symm⟩)
  rintro ⟨nu,_,a,e⟩
  have nz : a ≠ 0 := by rintro rfl; simp [e] at nu
  exact h (Submodule.mem_span_singleton.mpr ⟨a⁻¹,by rw [e,inv_smul_smul₀ nz]⟩)

end

/-- Claim 2 in the proof of Lemma F.5 (Three residual directions). Assume the
configuration and basis of (ii) in the case of a least separation of order two.
On either side, varying the private basis gives three nonparallel nonzero residuals. -/
theorem threeResidualDirections {b : Block} (K : Configuration b) (X : Finset (Fin K.H.h))
    (least : LeastSeparation K.H 2 X) (D : Coordinates K.H X 2) :
    ∀ Z, ∃ u : Fin 3 → Fin K.H.d → ℚ, (∀ i, u i ∈ D.residuals Z ∧ u i ≠ 0) ∧
      Pairwise fun i j ↦ ¬ Parallel (u i) (u j) := by
  intro Z
  obtain ⟨u,hu,nu,_⟩ := threeResidualDirections_aux_escape D Z least 0 0
  obtain ⟨v,hv,nv,hvu⟩ := threeResidualDirections_aux_escape D Z least 0 u
  obtain ⟨w,hw,hwu,hwv⟩ := threeResidualDirections_aux_escape D Z least u v
  have nz {a b : Fin K.H.d → ℚ} (h : a ∉ Submodule.span ℚ {b}) : a ≠ 0 :=
    fun e ↦ h (e.symm ▸ Submodule.zero_mem _)
  refine ⟨![u,v,w],?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨hu,nz nu⟩
    · exact ⟨hv,nz nv⟩
    · exact ⟨hw,nz hwu⟩
  · obtain ⟨hvu',huv⟩ := threeResidualDirections_aux_avoid hvu
    obtain ⟨hwu',huw⟩ := threeResidualDirections_aux_avoid hwu
    obtain ⟨hwv',hvw⟩ := threeResidualDirections_aux_avoid hwv
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact huv | exact hvu' | exact huw | exact hwu' | exact hvw | exact hwv'

end GroupOptimization.DeltaModularIP
end
