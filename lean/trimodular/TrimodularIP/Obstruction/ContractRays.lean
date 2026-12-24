import TrimodularIP.Obstruction.ContractData

/-! # Projected rays lift, and marked triples persist -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

theorem rigid (hm : MassRows D F γ) (hr : PositionRay D r) (hi : (D *ᵥ r) i = 1)
    (hu : (D *ᵥ u) i = 1) (hs : ∀ j, (D *ᵥ r) j = 0 → (D *ᵥ u) j = 0) : u = r := by
  have hp := pivot_ray hm hr (i := i) (by rw [position_apply,← realVec_mulVec];simp [hi])
  have he := hp.eq (y := realVec u) (fun j hj ↦ by
    simp only [position_apply,← realVec_mulVec,realVec_apply,Int.cast_eq_zero] at hj ⊢
    exact hs j hj)
  apply realVec_injective
  simpa [position_apply,← realVec_mulVec,hu] using he

variable {s : ℕ} {B : Matrix (Fin n) (Fin s) ℤ} {A : Matrix (Fin s) (Fin n) ℤ}
  {σ : ι → ι} {t v : Fin s → ℤ}

namespace Contract
variable (c : Contract D F e B A σ)
include c

theorem pull (h : LocalData D F γ I) (hr : PositionRay D e)
    (he : realVec e ∈ Projection.kernel D I) (ht : PositionRay (D.submatrix σ id * B) t)
    (hi : i ∈ footprint (D.submatrix σ id * B) I t) :
    ∃ r, PositionRay D r ∧ A *ᵥ r = t := by
  let M := ∑ j, |(D *ᵥ (B *ᵥ t)) j|
  let u := B *ᵥ t + M • e
  have hu (j) : (D *ᵥ e) j = 0 → (D *ᵥ u) j = ((D.submatrix σ id * B) *ᵥ t) j := by
    intro hj
    unfold u
    rw [eval,c.fixed j hj,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,hj,smul_zero,add_zero]
  have hn : 0 ≤ D *ᵥ u := by
    intro j
    rcases hr.binary h.rows.tu j with hj|hj
    · rw [hu _ hj];exact ht.2 _
    have hb : |(D *ᵥ (B *ᵥ t)) j| ≤ M :=
      single_le_sum (f := fun j ↦ |(D *ᵥ (B *ᵥ t)) j|) (fun _ _ ↦ abs_nonneg _) (mem_univ _)
    change (0:ℤ) ≤ (D *ᵥ u) j
    unfold u
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,hj,smul_eq_mul,mul_one]
    linarith [abs_le.mp hb]

  obtain ⟨hi',hh⟩ := mem_footprint.mp hi
  have hm := c.mass h he ⟨i,hi'⟩
  have hz : (D *ᵥ e) i = 0 := by
    simpa only [← realVec_mulVec,realVec_apply,Int.cast_eq_zero] using mem_kernel.mp he i hi'
  obtain ⟨r,hp,hi'',hle⟩ := peel h.rows hn (i := i) (by rwa [hu i hz])
  refine ⟨r,hp,rigid hm ht ((ht.binary hm.tu i).resolve_left hh) ?_ ?_⟩
  · rw [c.project,c.site he hi',hi'']
  intro j hj
  rw [c.project]
  apply le_antisymm _ (hp.2 _)
  exact (hle _).trans_eq (by rw [hu _ (c.kept _),eval,c.fixed _ (c.kept _)]; rwa [eval] at hj)

theorem trace (h : LocalData D F γ I) (hr : PositionRay D e)
    (he : realVec e ∈ Projection.kernel D I) (ht : PositionRay (D.submatrix σ id * B) t)
    (hn : (footprint (D.submatrix σ id * B) I t).Nonempty) :
    ∃ r, PositionRay D r ∧ footprint D I r = footprint (D.submatrix σ id * B) I t := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨r,hp,rfl⟩ := c.pull h hr he ht hi
  exact ⟨_,hp,(c.footprint_eq he _).symm⟩


theorem universal (h : LocalData D F γ I) (hr : PositionRay D e)
    (he : realVec e ∈ Projection.kernel D I) (hh : centered F k (realVec e) = -1)
    (hi : i ∈ I) (hu : Universal D I (centered F k) i) :
    Universal (D.submatrix σ id * B) I (centered (F * realMat B) k) i := by
  intro t ht
  obtain ⟨r,hp,rfl⟩ := c.pull h hr he ht.1 (i := i) (by rw [ht.2];simp)
  have hl : IsLift D I i r := ⟨hp,(c.footprint_eq he _).symm.trans ht.2⟩
  have hd := disjoint_lift h hi hl hu hr he hh
  change -((F * realMat B) *ᵥ realVec (A *ᵥ r)) k = _
  rw [← mulVec_mulVec,← realVec_mulVec,c.avoid _ hd]
  exact hu r hl

theorem marked (h : LocalData D F γ I) (hr : PositionRay D e)
    (he : realVec e ∈ Projection.kernel D I) (hh : centered F k (realVec e) = -1)
    (hn : NoTwo D I) (hu : ∀ i ∈ S, Universal D I (centered F k) i)
    (hm : Marked D I S) : Marked (D.submatrix σ id * B) I S := by
  obtain ⟨hc,r,hp,hf⟩ := hm
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨hi',hnz⟩ := mem_footprint.mp (show i ∈ footprint D I r by rwa [hf])
  have hx := c.mass h he ⟨i,hi'⟩
  let D' := D.submatrix σ id * B
  have ha : 0 ≤ D' *ᵥ (A *ᵥ r) := fun j ↦ by unfold D';rw [c.project];exact hp.2 _
  obtain ⟨t,ht,hti,hle⟩ := peel hx ha (i := i) (by rwa [c.project,c.site he hi'])
  have hit := mem_footprint.mpr ⟨hi',show (D' *ᵥ t) i ≠ 0 from ne_of_eq_of_ne hti one_ne_zero⟩
  have hs : footprint D' I t ⊆ S := by
    rw [← hf,← c.footprint_eq he]
    intro j hj
    obtain ⟨hj,hh⟩ := mem_footprint.mp hj
    exact mem_footprint.mpr ⟨hj,ne_of_gt ((lt_of_le_of_ne (ht.2 j) (Ne.symm hh)).trans_le (hle j))⟩
  refine ⟨hc,t,ht,?_⟩
  by_contra hes
  obtain ⟨u,hv,rfl⟩ := c.pull h hr he ht hit
  have heq : footprint D I u = footprint D' I (A *ᵥ u) := (c.footprint_eq he _).symm
  have hz := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hes⟩)
  have hl : IsLift D I i u := by
    refine ⟨hv,?_⟩
    have hz' := hn u hv
    rw [heq] at hz'
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (heq.symm ▸ hit)) (by
      rw [card_singleton,heq];omega)).symm
  have hd := disjoint_lift h hi' hl (hu i hi) hr he hh
  have hne : u = r := by
    refine rigid h.rows hp ((hp.binary h.rows.tu i).resolve_left hnz) ?_ (fun j hj ↦ ?_)
    · rwa [c.project,c.site he hi'] at hti
    by_cases hzero : (D *ᵥ e) j = 0
    · have := hle j

      rw [c.project,c.project,c.fixed j hzero,hj] at this
      exact le_antisymm this (hv.2 j)
    exact not_ne_iff.mp (fun hne ↦ Set.disjoint_left.mp hd hne hzero)
  subst u
  exact hes (heq.symm.trans hf)

end Contract
end GroupOptimization.TrimodularIP.Obstruction
