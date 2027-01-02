import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ChartsAndSmallBases
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.LatticeBasesAndDuality

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

section

private theorem latticeBasesAndSmallEquations_aux_basis (L : RationalSpace E) :
    ∃ Φ : Matrix E (Fin (finrank ℚ L)) ℤ, LatticeBasis Φ L := by
  let b : Basis (Fin (finrank ℚ L)) ℤ (lattice L) :=
    (finBasis ℤ (Saturation.integralPoints L)).reindex
      (finCongr (Saturation.finrank_integralPoints L))
  refine ⟨Matrix.of (fun i j ↦ (b j).val i),
    b.linearIndependent.map' (lattice L).subtype (Submodule.ker_subtype _),?_⟩
  change Submodule.span ℤ (Set.range ((lattice L).subtype ∘ b)) = _
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]

private theorem latticeBasesAndSmallEquations_aux_extend {I : Type} [Fintype I] {L : RationalSpace E}
    {Φ : Matrix E I ℤ} (h : LatticeBasis Φ L) :
    IntegralBasis Φ L ∧ ∀ v : I → ℤ, ∃ y, Φᵀ *ᵥ y = v := by
  let b : Basis I ℤ (lattice L) := (Basis.span h.1).map (LinearEquiv.ofEq _ _ h.2)
  have hb (i) : (b i).val = Φ.col i := Basis.coe_span_apply h.1 i
  constructor
  · have e : (fun j ↦ (Saturation.rationalBasis (L := L) b j).val) = (overQ Φ).col := by
      funext j i
      rw [Saturation.rationalBasis_apply (L:=L) b j]
      change ((b j).val i : ℚ) = _
      rw [hb]; rfl
    rw [IntegralBasis, BasisMatrix, ← e]
    let c := Saturation.rationalBasis (L:=L) b
    refine ⟨c.linearIndependent.map' L.subtype (Submodule.ker_subtype _),?_⟩
    change Submodule.span ℚ (Set.range (L.subtype ∘ c)) = L
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]
  · intro v
    let e := Fintype.equivFin I
    obtain ⟨a,B,hB⟩ := ((latticeBasesAndDuality L).1 (b.reindex e)).1
    let f := B.constr ℤ (Sum.elim (v ∘ e.symm) (fun _ ↦ (0:ℤ)))
    let g : (E → ℤ) →ₗ[ℤ] lattice (⊤ : RationalSpace E) :=
      LinearMap.id.codRestrict _ (fun _ ↦ trivial)
    let p := f.comp g
    let y := fun i ↦ p (Pi.basisFun ℤ E i)
    refine ⟨y, ?_⟩
    ext i
    have hg : g (Φ.col i) = B (.inl (e i)) := by
      apply Subtype.ext
      rw [hB, Basis.reindex_apply, Equiv.symm_apply_apply, hb]; rfl
    change Φ.col i ⬝ᵥ y = _
    have hy (x : E → ℤ) : x ⬝ᵥ y = p x := by
      have h := congrArg p ((Pi.basisFun ℤ E).sum_repr x)
      rw [map_sum] at h
      simp only [map_smul,Pi.basisFun_repr,smul_eq_mul] at h
      exact h
    rw [hy, show p (Φ.col i) = f (g (Φ.col i)) from rfl, hg]
    simp [f]

private theorem latticeBasesAndSmallEquations_aux_criterion (Z R : RationalSpace E) (F : Matrix (Fin s) E ℤ)
    (cut : Z = R ⊓ kernel F) (onto : ∀ ξ, ∃ y ∈ lattice R, F *ᵥ y = ξ) :
    ∀ x ∈ R, ∀ t : ℕ, 1 ≤ t →
      ((∃ z ∈ Z, ∃ w : E → ℤ, x = z + fun i ↦ (t : ℚ) * w i) ↔
      ∃ ξ : Fin s → ℤ, overQ F *ᵥ x = fun i ↦ (t : ℚ) * ξ i) := by
  intro x hx t _
  have cast (w : E → ℤ) : overQ F *ᵥ (fun i ↦ (w i : ℚ)) =
      fun i ↦ ((F *ᵥ w) i : ℚ) := by
    ext i
    simp [overQ, mulVec, dotProduct]
  rw [cut]
  constructor
  · rintro ⟨z,⟨_,hz⟩,w,rfl⟩
    change overQ F *ᵥ z = 0 at hz
    refine ⟨F *ᵥ w, ?_⟩
    change overQ F *ᵥ (z + (t : ℚ) • (fun i ↦ (w i : ℚ))) = _
    rw [mulVec_add,hz,zero_add,mulVec_smul,cast]
    rfl
  · rintro ⟨ξ,e⟩
    obtain ⟨w,hw,rfl⟩ := onto ξ
    let z := (t:ℚ) • (fun i ↦ (w i : ℚ))
    refine ⟨x - z, ⟨R.sub_mem hx (R.smul_mem _ hw), ?_⟩,w,(sub_add_cancel x z).symm⟩
    change overQ F *ᵥ (x - z) = 0
    unfold z
    rw [mulVec_sub,sub_eq_zero,e,mulVec_smul,cast]
    rfl

private theorem latticeBasesAndSmallEquations_aux_dim (U R : RationalSpace E) :
    finrank ℚ (dual U) - finrank ℚ (dual R) = finrank ℚ R - finrank ℚ U := by
  have h : finrank ℚ U + finrank ℚ (dual U) = Fintype.card E :=
    Binary.finrank_add_finrank_dual U
  have k : finrank ℚ R + finrank ℚ (dual R) = Fintype.card E :=
    Binary.finrank_add_finrank_dual R
  omega

private theorem latticeBasesAndSmallEquations_aux_dual (U R : RationalSpace E)
    {Y : Matrix E (Fin (finrank ℚ (dual U) - finrank ℚ (dual R))) ℤ}
    (hy : SmallExtension (dual R) (dual U) Y) :
    ∃ F, SmallEquations U R F ∧
      ∀ i : Fin (finrank ℚ R - finrank ℚ U), F.row i = Y.col (i.cast (latticeBasesAndSmallEquations_aux_dim U R).symm) := by
  let e := finCongr (latticeBasesAndSmallEquations_aux_dim U R).symm
  let F := Yᵀ.submatrix e id
  obtain ⟨A,hA⟩ := latticeBasesAndSmallEquations_aux_basis (dual R)
  have ha := (latticeBasesAndSmallEquations_aux_extend hA).1
  obtain ⟨hb,onto⟩ := latticeBasesAndSmallEquations_aux_extend (hy.2.1 A hA)
  have decomp : dual R ⊔ row F = dual U := by
    refine (congrArg (· ⊔ row F) ha.2.symm).trans (Eq.trans ?_ hb.2)
    rw [row, ← Submodule.span_union]
    congr 1
    ext x
    constructor
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr (e i),rfl⟩
    · rintro ⟨i | i,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · obtain ⟨j,rfl⟩ := e.surjective i
        exact Or.inr ⟨j,rfl⟩
  have cut : U = R ⊓ kernel F := by
    have h := congrArg (Shared.Binary.dual (K:=ℚ)) decomp
    change Binary.dual (Binary.dual R ⊔ Cap.rowSpace F) = Binary.dual (Binary.dual U) at h
    rw [Binary.dual_sup, Binary.dual_dual, Binary.dual_dual, Cap.dual_rowSpace] at h
    exact h.symm
  have lift (ξ) : ∃ y ∈ lattice R, F *ᵥ y = ξ := by
    obtain ⟨y,ey⟩ := onto (Sum.elim (fun _ ↦ 0) (ξ ∘ e.symm))
    refine ⟨y,?_,?_⟩
    · change (fun i ↦ (y i : ℚ)) ∈ R
      have h : kernel Aᵀ = R := by
        have hr : Cap.rowSpace Aᵀ = Binary.dual R := ha.2
        rw [kernel,overQ,← Cap.dual_rowSpace,hr,Binary.dual_dual]
      rw [← h, kernel,LinearMap.mem_ker,mulVecLin_apply]
      ext i
      have z : (Aᵀ *ᵥ y) i = 0 := congrFun ey (.inl i)
      simpa [overQ,mulVec,dotProduct] using congrArg (Int.cast (R:=ℚ)) z
    · ext i
      exact (congrFun ey (.inr (e i))).trans (congrArg ξ (e.symm_apply_apply i))
  refine ⟨F,⟨?_,cut,lift,latticeBasesAndSmallEquations_aux_criterion U R F cut lift⟩,fun i ↦ rfl⟩
  intro i j
  have h := hy.1 j (e i)
  rw [← (latticeBasesAndDuality R).2.2.1,← (latticeBasesAndDuality U).2.2.1,← latticeBasesAndSmallEquations_aux_dim U R]
  exact h

open Finset in
private theorem latticeBasesAndSmallEquations_aux_short {I : Type} [Fintype I] (H : Submodule ℤ (I → ℤ))
    (hp : 0 < H.toAddSubgroup.index) (z : I → ℤ) :
    ∃ w : I → ℤ, 0 ≤ w ∧ (∑ i, w i) < (H.toAddSubgroup.index : ℤ) ∧
      (∀ i, 0 ≤ z i → w i ≤ z i) ∧ z - w ∈ H := by
  let d := H.toAddSubgroup.index
  have pos : (0 : ℤ) < d := by exact_mod_cast hp
  let G := (I → ℤ) ⧸ H
  have hg : 0 < Nat.card G := hp
  let : Finite G := Nat.finite_of_card_ne_zero hg.ne'
  let : Fintype G := Fintype.ofFinite G
  have card : Fintype.card G = d := (Nat.card_eq_fintype_card (α:=G)).symm
  let a := fun i ↦ (z i % (d:ℤ)).toNat
  let T := univ.sigma fun i ↦ range (a i)
  let f := fun p : Σ _ : I, ℕ ↦ (Pi.single p.1 (1 : ℤ) : I → ℤ)
  have total (i) : (∑ p ∈ T, f p) i = z i % (d:ℤ) := by
    unfold T
    rw [sum_sigma]
    simp [f, Pi.single_apply, a, Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')]
  obtain ⟨S,hs,he,hc⟩ :=
    GroupConstrainedIP.Decomposition.short_subsum (fun p ↦ H.mkQ (f p)) T
  let w := ∑ p ∈ S, f p
  have hn (p i) : 0 ≤ f p i := by simp [f, Pi.single_apply]; split <;> simp
  refine ⟨w, fun i ↦ ?_, ?_, ?_, ?_⟩
  · simp only [w,Finset.sum_apply]
    exact sum_nonneg fun p _ ↦ hn p i
  · have sum : ∑ i, w i = (S.card : ℤ) := by
      simp only [w,Finset.sum_apply]
      rw [sum_comm]
      simp [f,Pi.single_apply]
    rw [sum]
    rw [card] at hc
    exact_mod_cast hc
  · intro i hi
    have le : z i % (d:ℤ) ≤ z i := by
      rw [Int.emod_def]
      exact sub_le_self _ (mul_nonneg pos.le (Int.ediv_nonneg hi pos.le))
    apply le_trans _ le
    rw [← total]
    simp only [w,Finset.sum_apply]
    exact sum_le_sum_of_subset_of_nonneg hs (fun p _ _ ↦ hn p i)
  · have eq : z - ∑ p ∈ T, f p = d • (fun i ↦ z i / (d:ℤ)) := by
      ext i
      rw [Pi.sub_apply,total,Pi.smul_apply, nsmul_eq_mul,Int.emod_def]
      abel
    have hm : z - ∑ p ∈ T, f p ∈ H := by
      rw [eq]; exact H.toAddSubgroup.nsmul_index_mem _
    rw [← Submodule.Quotient.mk_eq_zero] at hm ⊢
    change H.mkQ (z - ∑ p ∈ T, f p) = 0 at hm
    change H.mkQ (z - ∑ p ∈ S, f p) = 0
    rw [map_sub,map_sum,he,← map_sum,← map_sub]
    exact hm

private def latticeBasesAndSmallEquations_aux_proj {I : Type} (L : RationalSpace E) (J : I → E) :=
  (lattice L).map (read ℤ J)

private theorem latticeBasesAndSmallEquations_aux_bounds {I : Type} [Fintype I] [DecidableEq I] (L : RationalSpace E)
    (J : I → E) (X : Matrix E I ℚ) (hc : Chart L J X) :
    let d := (latticeBasesAndSmallEquations_aux_proj L J).toAddSubgroup.index
    0 < d ∧ d ≤ μ L ∧ ∀ i j, |X i j| * (d : ℚ) ≤ μ L := by
  intro d
  let k := finrank ℚ L
  let e : Fin k ≃ I := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, show k = Fintype.card I from
      (congrArg (fun V : RationalSpace E ↦ finrank ℚ V) hc.1.2.symm).trans (finrank_span_eq_card hc.1.1)])
  let b : Basis (Fin k) ℤ (lattice L) :=
    (finBasis ℤ (Saturation.integralPoints L)).reindex
      (finCongr (Saturation.finrank_integralPoints L))
  let Φ := Matrix.of fun i j ↦ (b j).val i
  let M := Φ.submatrix J e.symm
  let P := Φ.submatrix (J ∘ e) id
  have basis : IntegralBasis Φ L := Intersection.presents_rows b
  have left (v) : X *ᵥ v ∈ L := by
    rw [← hc.1.2,← range_mulVecLin]
    exact ⟨v,rfl⟩
  have readX {x} (h : x ∈ L) : X *ᵥ (x ∘ J) = x := by
    rw [← hc.1.2,← range_mulVecLin] at h
    obtain ⟨v,rfl⟩ := h
    have ee : X.mulVecLin v ∘ J = v := by
      change X.submatrix J id *ᵥ v = v
      rw [hc.2,one_mulVec]
    rw [ee,mulVecLin_apply]
  have hin : Function.Injective J := by
    intro i j hij
    have he := congrArg (fun m : Matrix I I ℚ ↦ m i i) hc.2
    have hf := congrArg (fun m : Matrix I I ℚ ↦ m j i) hc.2
    by_contra h
    simp [submatrix_apply,hij,Ne.symm h] at he hf
    exact one_ne_zero (he.symm.trans hf)
  let f : Fin k ↪ E := ⟨J ∘ e,hin.comp e.injective⟩
  have piv : BasisSet L (Set.range f) := by
    constructor
    · intro x y eq
      have same : x.val ∘ J = y.val ∘ J := funext fun i ↦
        congrFun eq ⟨J i, e.surjective i |>.imp fun a ha ↦ congrArg J ha⟩
      exact Subtype.ext ((readX x.property).symm.trans (same ▸ readX y.property))
    · intro x
      have mem (i : I) : J i ∈ Set.range f := ⟨e.symm i, congrArg J (e.apply_symm_apply i)⟩
      let v := fun i ↦ x ⟨J i,mem i⟩
      refine ⟨⟨_,left v⟩,?_⟩
      funext ⟨_,j,rfl⟩
      change (X.submatrix J id *ᵥ v) (e j) = _
      rw [hc.2,one_mulVec]; rfl
  obtain ⟨Y,hy,_,⟨A,hA,small⟩,_⟩ := chartsAndSmallBases.1 L Φ f basis piv
  obtain ⟨_,_,hπ,_⟩ := (latticeBasesAndDuality L).1 b
  have nz : P.det ≠ 0 := by
    rw [← Int.cast_ne_zero (α:=ℚ),Int.cast_det]
    exact chartsAndSmallBases_aux_valid L Φ f basis piv
  have det : M.det.natAbs = P.det.natAbs := by
    rw [← Int.ofNat_inj,Int.natCast_natAbs,Int.natCast_natAbs]
    have eq : M.submatrix e e = P := by ext; simp [P,M]
    rw [← eq]
    exact (abs_det_submatrix_equiv_equiv e e M).symm
  have hs : latticeBasesAndSmallEquations_aux_proj L J = Submodule.span ℤ (Set.range M.col) := by
    have hr : Set.range M.col = Set.range ((read ℤ J) ∘ (lattice L).subtype ∘ b) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩; exact ⟨e.symm i,rfl⟩
      · rintro ⟨i,rfl⟩; obtain ⟨j,rfl⟩ := e.symm.surjective i; exact ⟨j,rfl⟩
    rw [hr, Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span,
      Basis.span_eq, Submodule.map_subtype_top]
    rfl
  have dd : d = P.det.natAbs := by
    unfold d
    rw [hs,Triangular.index_span_cols M (Int.natAbs_ne_zero.mp
      (det.trans_ne (Int.natAbs_ne_zero.mpr nz))),det]
  have hd : 0 < d := by rw [dd]; exact Int.natAbs_pos.mpr nz
  refine ⟨hd,?_,?_⟩
  · have hm : (π Φ f).natAbs ≤ μ L := by
      rw [natAbs_π]
      exact ((integralBasis_iff Φ L).mp basis).atMost_iff.mp (Cap.rho_le_iff.mp le_rfl) _
    rw [hπ] at hm
    rw [dd]; exact hm
  · intro i j
    obtain ⟨j,rfl⟩ := e.surjective j
    have col : Y.col j = X.col (e j) := by
      have h := readX (hy.1.2.le (Submodule.subset_span (Set.mem_range_self j)))
      have iden : Y.col j ∘ J = Pi.single (e j) 1 := by
        ext l
        obtain ⟨l,rfl⟩ := e.surjective l
        change Y.submatrix f id l j = _
        rw [hy.2]
        simp [Matrix.one_apply, Pi.single_apply]
      rw [iden,mulVec_single_one] at h
      exact h.symm
    have eq : (A i j : ℚ) = (P.det : ℚ) * X i (e j) := by
      rw [← show Y i j = X i (e j) from congrFun col i]
      have h := congrArg (fun W : Matrix E (Fin k) ℚ ↦ W i j) hA
      rw [hπ] at h
      exact h
    have le : |(A i j : ℚ)| ≤ μ L := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast small i j
    rw [eq,abs_mul,mul_comm,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,← dd] at le
    exact le

variable {h : ℕ}

private structure latticeBasesAndSmallEquations_aux_flag (U R : RationalSpace E) (r h : ℕ) where
  sub : U ≤ R
  I : Fin r → E
  J : Fin h → E
  X : Matrix E (Fin r) ℚ
  C : Matrix E (Fin r ⊕ Fin h) ℚ
  base : Chart U I X
  big : Chart R (Sum.elim I J) C

private def latticeBasesAndSmallEquations_aux_cast {I : Type} (x : I → ℤ) := fun i ↦ (x i : ℚ)

private def latticeBasesAndSmallEquations_aux_theta {U R : RationalSpace E} (P : latticeBasesAndSmallEquations_aux_flag U R r h) :
    (E → ℤ) →ₗ[ℤ] (Fin h → ℚ) where
  toFun x := fun j ↦ x (P.J j) - (P.X *ᵥ latticeBasesAndSmallEquations_aux_cast (x ∘ P.I)) (P.J j)
  map_add' x y := by
    have eq : latticeBasesAndSmallEquations_aux_cast ((x + y) ∘ P.I) = latticeBasesAndSmallEquations_aux_cast (x ∘ P.I) + latticeBasesAndSmallEquations_aux_cast (y ∘ P.I) := by
      ext; simp [latticeBasesAndSmallEquations_aux_cast]
    ext; simp [eq,mulVec_add]; ring
  map_smul' z x := by
    have eq : latticeBasesAndSmallEquations_aux_cast ((z • x) ∘ P.I) = (z:ℚ) • latticeBasesAndSmallEquations_aux_cast (x ∘ P.I) := by
      ext; simp [latticeBasesAndSmallEquations_aux_cast]
    ext i
    simp only [eq,mulVec_smul,Pi.smul_apply, RingHom.id_apply]
    simp; ring

private def latticeBasesAndSmallEquations_aux_pivot {U R : RationalSpace E} (P : latticeBasesAndSmallEquations_aux_flag U R r h)
    (j : Fin h) (y : E → ℤ) : Prop :=
  y ∈ lattice R ∧ (∀ k < j, latticeBasesAndSmallEquations_aux_theta P y k = 0) ∧ 0 < latticeBasesAndSmallEquations_aux_theta P y j

private def latticeBasesAndSmallEquations_aux_best {U R : RationalSpace E} (P : latticeBasesAndSmallEquations_aux_flag U R r h)
    (j : Fin h) (y : E → ℤ) : Prop :=
  latticeBasesAndSmallEquations_aux_pivot P j y ∧ ∀ z, latticeBasesAndSmallEquations_aux_pivot P j z → latticeBasesAndSmallEquations_aux_theta P y j ≤ latticeBasesAndSmallEquations_aux_theta P z j

omit [Fintype E] in
private theorem latticeBasesAndSmallEquations_aux_read {I : Type} [Fintype I] [DecidableEq I]
    {L : RationalSpace E} {J : I → E} {X : Matrix E I ℚ} (hc : Chart L J X)
    {x} (h : x ∈ L) : X *ᵥ (x ∘ J) = x := by
  rw [← hc.1.2,← range_mulVecLin] at h
  obtain ⟨v,rfl⟩ := h
  have e : X.mulVecLin v ∘ J = v := by
    change X.submatrix J id *ᵥ v = v
    rw [hc.2,one_mulVec]
  rw [e,mulVecLin_apply]

variable {U R : RationalSpace E}

omit [Fintype E] in
private theorem latticeBasesAndSmallEquations_aux_zero (P : latticeBasesAndSmallEquations_aux_flag U R r h) (x : E → ℤ) (hx : x ∈ lattice R) :
    latticeBasesAndSmallEquations_aux_theta P x = 0 ↔ x ∈ lattice U := by
  have h : latticeBasesAndSmallEquations_aux_cast x ∈ R := hx
  have k : P.X *ᵥ (latticeBasesAndSmallEquations_aux_cast x ∘ P.I) ∈ U := by
    apply P.base.1.2.le
    rw [← range_mulVecLin]
    exact ⟨_,rfl⟩
  constructor
  · intro he
    change latticeBasesAndSmallEquations_aux_cast x ∈ U
    have same : latticeBasesAndSmallEquations_aux_cast x ∘ Sum.elim P.I P.J =
        (P.X *ᵥ (latticeBasesAndSmallEquations_aux_cast x ∘ P.I)) ∘ Sum.elim P.I P.J := by
      funext i
      cases i with
      | inl i =>
        change _ = (P.X.submatrix P.I id *ᵥ (latticeBasesAndSmallEquations_aux_cast x ∘ P.I)) i
        rw [P.base.2,one_mulVec]; rfl
      | inr j => exact sub_eq_zero.mp (congrFun he j)
    rwa [← latticeBasesAndSmallEquations_aux_read P.big h,same,latticeBasesAndSmallEquations_aux_read P.big (P.sub k)]
  · intro hU
    ext j
    change latticeBasesAndSmallEquations_aux_cast x (P.J j) - (P.X *ᵥ (latticeBasesAndSmallEquations_aux_cast x ∘ P.I)) (P.J j) = 0
    rw [latticeBasesAndSmallEquations_aux_read P.base (show latticeBasesAndSmallEquations_aux_cast x ∈ U from hU),sub_self]

omit [Fintype E] in
private theorem latticeBasesAndSmallEquations_aux_span (P : latticeBasesAndSmallEquations_aux_flag U R r h) (Y : Matrix E (Fin h) ℤ)
    (opt : ∀ j, latticeBasesAndSmallEquations_aux_best P j (Y.col j)) :
    lattice U ⊔ Submodule.span ℤ (Set.range Y.col) = lattice R := by
  let N := lattice U ⊔ Submodule.span ℤ (Set.range Y.col)
  apply le_antisymm
  · apply sup_le (fun _ h ↦ P.sub h)
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (opt j).1.1
  have step (k : ℕ) (hk : k ≤ h) : ∀ x ∈ lattice R,
      (∀ j : Fin h, j.val < k → latticeBasesAndSmallEquations_aux_theta P x j = 0) → x ∈ N := by
    induction hk using Nat.decreasingInduction with
    | self =>
      intro x hx q
      exact Submodule.mem_sup_left ((latticeBasesAndSmallEquations_aux_zero P x hx).mp (funext fun j ↦ q j j.isLt))
    | of_succ k hk ih =>
      intro x hx q
      let j : Fin h := ⟨k,hk⟩
      let y := Y.col j
      have hy := (opt j).1
      have pos : 0 < latticeBasesAndSmallEquations_aux_theta P y j := hy.2.2
      let a := ⌊latticeBasesAndSmallEquations_aux_theta P x j / latticeBasesAndSmallEquations_aux_theta P y j⌋
      let z := x - a • y
      have hz : z ∈ lattice R := (lattice R).sub_mem hx ((lattice R).smul_mem _ hy.1)
      have ht (l) : latticeBasesAndSmallEquations_aux_theta P z l = latticeBasesAndSmallEquations_aux_theta P x l - (a:ℚ) * latticeBasesAndSmallEquations_aux_theta P y l := by
        unfold z
        rw [map_sub,map_smul]
        simp
      have prev (l) (hl : l < j) : latticeBasesAndSmallEquations_aux_theta P z l = 0 := by
        rw [ht,q _ hl,hy.2.1 l hl,mul_zero,sub_zero]
      have equal : latticeBasesAndSmallEquations_aux_theta P z j = 0 := by
        have lb := (le_div_iff₀ pos).mp (Int.floor_le (latticeBasesAndSmallEquations_aux_theta P x j / latticeBasesAndSmallEquations_aux_theta P y j))
        have ub := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one (latticeBasesAndSmallEquations_aux_theta P x j / latticeBasesAndSmallEquations_aux_theta P y j))
        change (a:ℚ) * _ ≤ _ at lb
        change _ < ((a:ℚ) + 1) * _ at ub
        by_contra ne
        have pz : 0 < latticeBasesAndSmallEquations_aux_theta P z j := lt_of_le_of_ne (by rw [ht]; exact sub_nonneg.mpr lb) (Ne.symm ne)
        have hle : latticeBasesAndSmallEquations_aux_theta P y j ≤ latticeBasesAndSmallEquations_aux_theta P z j := (opt j).2 z ⟨hz,prev,pz⟩
        rw [ht] at hle
        linarith
      have mem : z ∈ N := ih z hz fun l hl ↦ by
        rcases lt_or_eq_of_le (show l ≤ j from Nat.le_of_lt_succ hl) with lt | rfl
        · exact prev l lt
        · exact equal
      have m : y ∈ N := Submodule.mem_sup_right (Submodule.subset_span ⟨j,rfl⟩)
      exact (sub_add_cancel x (a • y)) ▸ N.add_mem mem (N.smul_mem a m)
  exact fun x hx ↦ step 0 (Nat.zero_le _) x hx fun j hj ↦ False.elim (Nat.not_lt_zero _ hj)

private theorem latticeBasesAndSmallEquations_aux_cert (P : latticeBasesAndSmallEquations_aux_flag U R r (finrank ℚ R - finrank ℚ U))
    (Y : Matrix E (Fin (finrank ℚ R - finrank ℚ U)) ℤ)
    (opt : ∀ j, latticeBasesAndSmallEquations_aux_best P j (Y.col j))
    (bd : EntriesAtMost Y (μ U - 1 + (finrank ℚ R - finrank ℚ U) * μ R))
    (sharp : U = ⊥ → EntriesAtMost Y (μ R)) : SmallExtension U R Y := by
  have eq := latticeBasesAndSmallEquations_aux_span P Y opt
  have le := Submodule.finrank_mono P.sub
  have rk (V : RationalSpace E) : finrank ℤ (lattice V) = finrank ℚ V :=
    Saturation.finrank_integralPoints V
  refine ⟨bd,?_,?_⟩
  · intro k Φ hΦ
    have sp : Submodule.span ℤ (Set.range (Φ.fromCols Y).col) = lattice R := by
      have e : Set.range (Φ.fromCols Y).col = Set.range Φ.col ∪ Set.range Y.col := by
        ext x
        constructor
        · rintro ⟨i|i,rfl⟩
          · exact Or.inl ⟨i,rfl⟩
          · exact Or.inr ⟨i,rfl⟩
        · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
          · exact ⟨.inl i,rfl⟩
          · exact ⟨.inr i,rfl⟩
      rw [e,Submodule.span_union,hΦ.2,eq]
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_,sp⟩
    have dim := linearIndependent_iff_card_eq_finrank_span.mp hΦ.1
    rw [Set.finrank,hΦ.2,rk,Fintype.card_fin] at dim
    rw [Set.finrank,sp,rk,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,dim,Nat.add_sub_of_le le]
  · intro hu
    have zero : lattice U = ⊥ := by
      rw [hu]
      ext x
      change (fun i ↦ (x i : ℚ)) = 0 ↔ x = 0
      simp [funext_iff]
    rw [zero,bot_sup_eq] at eq
    refine ⟨⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_,eq⟩,sharp hu⟩
    rw [Set.finrank,eq,rk,Fintype.card_fin,show finrank ℚ U = 0 by rw [hu]; simp,Nat.sub_zero]

private def latticeBasesAndSmallEquations_aux_floor (P : latticeBasesAndSmallEquations_aux_flag U R r h) (a : Fin r → ℤ) (k : Fin h) :=
  ⌊(P.X *ᵥ latticeBasesAndSmallEquations_aux_cast a) (P.J k)⌋

private def latticeBasesAndSmallEquations_aux_tail (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) (a : Fin r → ℤ) (b : Fin h → ℤ) :=
  latticeBasesAndSmallEquations_aux_floor P a + Pi.single j 1 + b

private def latticeBasesAndSmallEquations_aux_form (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) (a : Fin r → ℤ) (b : Fin h → ℤ) :=
  P.C *ᵥ latticeBasesAndSmallEquations_aux_cast (Sum.elim a (latticeBasesAndSmallEquations_aux_tail P j a b))

private def latticeBasesAndSmallEquations_aux_coefs {k : ℕ} (d : ℕ) (a : Fin k → ℤ) : Prop :=
  0 ≤ a ∧ (∑ i, a i) < (d:ℤ)

private theorem latticeBasesAndSmallEquations_aux_start (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) : ∃ x, latticeBasesAndSmallEquations_aux_pivot P j x := by
  let H := latticeBasesAndSmallEquations_aux_proj R (Sum.elim P.I P.J)
  let d := H.toAddSubgroup.index
  have hp : 0 < d := (latticeBasesAndSmallEquations_aux_bounds R _ _ P.big).1
  have mem : d • (Pi.single (Sum.inr j) 1 : Fin r ⊕ Fin h → ℤ) ∈ H :=
    H.toAddSubgroup.nsmul_index_mem _
  obtain ⟨x,hx,he⟩ := mem
  have left : x ∘ P.I = 0 := by
    funext i
    simpa [read,Pi.single_apply] using congrFun he (.inl i)
  have right (k) : x (P.J k) = if k = j then (d:ℤ) else 0 := by
    simpa [read,Pi.single_apply, mul_ite] using congrFun he (.inr k)
  have val (k) : latticeBasesAndSmallEquations_aux_theta P x k = (x (P.J k) : ℚ) := by
    change _ - (P.X *ᵥ latticeBasesAndSmallEquations_aux_cast (x ∘ P.I)) _ = _
    rw [left,show latticeBasesAndSmallEquations_aux_cast (0 : Fin r → ℤ) = 0 by ext; simp [latticeBasesAndSmallEquations_aux_cast],mulVec_zero]
    simp
  refine ⟨x,hx,fun k hk ↦ ?_,?_⟩
  · rw [val,right,ite_eq_right hk.ne,Int.cast_zero]
  · rw [val,right,ite_eq_left rfl]
    exact_mod_cast hp

private theorem latticeBasesAndSmallEquations_aux_shorten (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) (x : E → ℤ)
    (hx : latticeBasesAndSmallEquations_aux_pivot P j x) :
    ∃ a b y, latticeBasesAndSmallEquations_aux_coefs (latticeBasesAndSmallEquations_aux_proj U P.I).toAddSubgroup.index a ∧
      latticeBasesAndSmallEquations_aux_coefs (latticeBasesAndSmallEquations_aux_proj R (Sum.elim P.I P.J)).toAddSubgroup.index b ∧
      latticeBasesAndSmallEquations_aux_form P j a b = latticeBasesAndSmallEquations_aux_cast y ∧ latticeBasesAndSmallEquations_aux_pivot P j y ∧ latticeBasesAndSmallEquations_aux_theta P y j ≤ latticeBasesAndSmallEquations_aux_theta P x j := by
  obtain ⟨a,h0,ha,_,u,hu,eu⟩ :=
    latticeBasesAndSmallEquations_aux_short _ (latticeBasesAndSmallEquations_aux_bounds U _ _ P.base).1 (x ∘ P.I)
  let z := x - u
  have hz : z ∈ lattice R := (lattice R).sub_mem hx.1 (P.sub hu)
  have hI : z ∘ P.I = a := by
    change u ∘ P.I = x ∘ P.I - a at eu
    change x ∘ P.I - u ∘ P.I = _
    rw [eu,sub_sub_cancel]
  have same : latticeBasesAndSmallEquations_aux_theta P z = latticeBasesAndSmallEquations_aux_theta P x := by
    rw [show z = x - u from rfl,map_sub,(latticeBasesAndSmallEquations_aux_zero P u (P.sub hu)).mpr hu,sub_zero]
  let v := P.X *ᵥ latticeBasesAndSmallEquations_aux_cast a
  let w := z ∘ P.J - (latticeBasesAndSmallEquations_aux_floor P a + Pi.single j 1)
  have hval (k) : latticeBasesAndSmallEquations_aux_theta P x k = (z (P.J k) : ℚ) - v (P.J k) := by
    rw [← same]
    change _ - (P.X *ᵥ latticeBasesAndSmallEquations_aux_cast (z ∘ P.I)) _ = _
    rw [hI]
  have prev (k) (hk : k < j) : w k = 0 := by
    have e := hx.2.1 k hk
    rw [hval,sub_eq_zero] at e
    simp [w, latticeBasesAndSmallEquations_aux_floor,hk.ne,← show (z (P.J k):ℚ) =
      (P.X *ᵥ latticeBasesAndSmallEquations_aux_cast a) (P.J k) from e]
  have pos : 0 ≤ w j := by
    have e := hx.2.2
    rw [hval,sub_pos] at e
    have h : latticeBasesAndSmallEquations_aux_floor P a j < z (P.J j) := Int.floor_lt.mpr e
    simp [w]; omega
  obtain ⟨b,hb,bs,le,t,ht,et⟩ :=
    latticeBasesAndSmallEquations_aux_short _ (latticeBasesAndSmallEquations_aux_bounds R _ _ P.big).1 (Sum.elim (fun _ ↦ 0) w)
  let c := b ∘ Sum.inr
  have hlo (i) : b (.inl i) = 0 := le_antisymm (le (.inl i) le_rfl) (hb _)
  have hc : latticeBasesAndSmallEquations_aux_coefs (latticeBasesAndSmallEquations_aux_proj R (Sum.elim P.I P.J)).toAddSubgroup.index c := by
    rw [Fintype.sum_sum_type] at bs
    simp only [hlo, Finset.sum_const_zero, zero_add] at bs
    exact ⟨fun i ↦ hb (.inr i),bs⟩
  let y := z - t
  have hy : y ∈ lattice R := (lattice R).sub_mem hz ht
  have yi : y ∘ P.I = a := by
    funext i
    have hi : t (P.I i) = 0 - b (.inl i) := congrFun et (.inl i)
    change z (P.I i) - t (P.I i) = _
    rw [hi,hlo,sub_zero,sub_zero]
    exact congrFun hI i
  have yj (k) : y (P.J k) = latticeBasesAndSmallEquations_aux_tail P j a c k := by
    have hj : t (P.J k) = w k - c k := congrFun et (.inr k)
    change z (P.J k) - t (P.J k) = _
    rw [hj]
    simp only [latticeBasesAndSmallEquations_aux_tail,w,Pi.sub_apply,Pi.add_apply,Function.comp_apply]
    abel
  have yt (k) : latticeBasesAndSmallEquations_aux_theta P y k = latticeBasesAndSmallEquations_aux_theta P x k - ((w k:ℚ) - c k) := by
    rw [hval]
    change ((z (P.J k) - t (P.J k) : ℤ) : ℚ) - (P.X *ᵥ latticeBasesAndSmallEquations_aux_cast (y ∘ P.I)) _ = _
    rw [yi,show t (P.J k) = w k - c k from congrFun et (.inr k)]
    simp only [Int.cast_sub,v]; ring
  refine ⟨a,c,y,⟨h0,ha⟩,hc,?_,⟨hy,?_,?_⟩,?_⟩
  · have e : latticeBasesAndSmallEquations_aux_cast (Sum.elim a (latticeBasesAndSmallEquations_aux_tail P j a c)) =
        latticeBasesAndSmallEquations_aux_cast y ∘ Sum.elim P.I P.J := by
      funext k
      cases k with
      | inl i => exact congrArg Int.cast (congrFun yi i).symm
      | inr k => exact congrArg Int.cast (yj k).symm
    unfold latticeBasesAndSmallEquations_aux_form
    rw [e]; exact latticeBasesAndSmallEquations_aux_read P.big hy
  · intro k hk
    have e : c k ≤ w k := le (.inr k) (prev k hk).ge
    have f : c k = 0 := le_antisymm (e.trans_eq (prev k hk)) (hc.1 _)
    rw [yt,hx.2.1 k hk,prev k hk,f,sub_self,sub_zero]
  · change 0 < (y (P.J j):ℚ) - (P.X *ᵥ latticeBasesAndSmallEquations_aux_cast (y ∘ P.I)) (P.J j)
    rw [yi,yj,sub_pos]
    have lt : v (P.J j) < (latticeBasesAndSmallEquations_aux_floor P a j:ℚ) + 1 := Int.lt_floor_add_one _
    simp only [latticeBasesAndSmallEquations_aux_tail,Pi.add_apply,Pi.single_eq_same,Int.cast_add,Int.cast_one]
    exact lt.trans_le (le_add_of_nonneg_right (by exact_mod_cast (show 0 ≤ c j from hc.1 j)))
  · rw [yt]
    exact sub_le_self _ (sub_nonneg.mpr (Int.cast_le.mpr (le (.inr j) pos)))

private theorem latticeBasesAndSmallEquations_aux_est {I : Type} [Fintype I] (v w : I → ℚ) {m d : ℕ}
    (hd : 0 < d) (hv : ∀ i, |v i| * (d:ℚ) ≤ m) :
    |v ⬝ᵥ w| ≤ (m:ℚ) / d * (∑ i, |w i|) := by
  rw [dotProduct, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : (0:ℚ) < d)).mpr
    (hv i)) (abs_nonneg _)

private theorem latticeBasesAndSmallEquations_aux_bound (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h)
    (a : Fin r → ℤ) (b : Fin h → ℤ)
    (ha : latticeBasesAndSmallEquations_aux_coefs (latticeBasesAndSmallEquations_aux_proj U P.I).toAddSubgroup.index a)
    (hb : latticeBasesAndSmallEquations_aux_coefs (latticeBasesAndSmallEquations_aux_proj R (Sum.elim P.I P.J)).toAddSubgroup.index b)
    (y : E → ℤ) (ey : latticeBasesAndSmallEquations_aux_form P j a b = latticeBasesAndSmallEquations_aux_cast y) :
    ∀ i, (y i).natAbs ≤ μ U - 1 + h * μ R ∧ (U = ⊥ → (y i).natAbs ≤ μ R) := by
  let d := (latticeBasesAndSmallEquations_aux_proj U P.I).toAddSubgroup.index
  let m := (latticeBasesAndSmallEquations_aux_proj R (Sum.elim P.I P.J)).toAddSubgroup.index
  obtain ⟨hd,_,hu⟩ := latticeBasesAndSmallEquations_aux_bounds U _ _ P.base
  obtain ⟨hm,_,hr⟩ := latticeBasesAndSmallEquations_aux_bounds R _ _ P.big
  have pd : (0:ℚ) < d := by exact_mod_cast hd
  have pm : (0:ℚ) < m := by exact_mod_cast hm
  let u := P.X *ᵥ latticeBasesAndSmallEquations_aux_cast a
  let t := fun k ↦ ((latticeBasesAndSmallEquations_aux_tail P j a b k):ℚ) - u (P.J k)
  let M := P.C.submatrix id Sum.inr
  have mem : u ∈ U := by
    apply P.base.1.2.le
    rw [← range_mulVecLin]
    exact ⟨_,rfl⟩
  have split : latticeBasesAndSmallEquations_aux_cast y = u + M *ᵥ t := by
    have eq : latticeBasesAndSmallEquations_aux_cast (Sum.elim a (latticeBasesAndSmallEquations_aux_tail P j a b)) =
        (u ∘ Sum.elim P.I P.J) + Sum.elim (fun _ ↦ 0) t := by
      funext k
      cases k with
      | inl k =>
        change _ = (P.X.submatrix P.I id *ᵥ latticeBasesAndSmallEquations_aux_cast a) k + 0
        rw [P.base.2,one_mulVec,add_zero]; rfl
      | inr k =>
        change (latticeBasesAndSmallEquations_aux_tail P j a b k:ℚ) = u (P.J k) + t k
        unfold t; ring
    rw [← ey,latticeBasesAndSmallEquations_aux_form,eq,mulVec_add,latticeBasesAndSmallEquations_aux_read P.big (P.sub mem)]
    congr 1
    ext i
    simp [mulVec,dotProduct,Fintype.sum_sum_type,M]
  have small (i) : |u i| < μ U := by
    have lt : ∑ l, |latticeBasesAndSmallEquations_aux_cast a l| < (d:ℚ) := by
      have z (l) : (0:ℚ) ≤ a l := by exact_mod_cast (show 0 ≤ a l from ha.1 l)
      simp only [latticeBasesAndSmallEquations_aux_cast,abs_of_nonneg (z _)]
      exact_mod_cast ha.2
    have pu : (0:ℚ) < μ U := by exact_mod_cast (show 0 < μ U from Cap.rho_pos _)
    refine (latticeBasesAndSmallEquations_aux_est _ _ hd (hu i)).trans_lt ?_
    exact (mul_lt_mul_of_pos_left lt (div_pos pu pd)).trans_eq (div_mul_cancel₀ _ pd.ne')
  have wt : ∑ k, ((((Pi.single j 1 : Fin h → ℤ) k : ℤ) : ℚ) + b k) ≤ (m : ℚ) := by
    have l : (1 : ℤ) + ∑ k, b k ≤ m := by have := hb.2; unfold m; omega
    rw [Finset.sum_add_distrib]
    simp only [← Int.cast_sum]
    simp only [Pi.single_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact_mod_cast l
  have nn (k) : 0 ≤ (((Pi.single j 1 : Fin h → ℤ) k : ℤ) : ℚ) + b k :=
    add_nonneg (by by_cases hh : k = j <;> simp [hh]) (by exact_mod_cast (show 0 ≤ b k from hb.1 k))
  intro i
  have aux (k : ℕ) (hk : ∑ l, |t l| ≤ k * (m:ℚ)) : |(M *ᵥ t) i| ≤ k * (μ R:ℚ) := by
    refine (latticeBasesAndSmallEquations_aux_est (M.row i) t hm (fun l ↦ hr i (.inr l))).trans ?_
    refine (mul_le_mul_of_nonneg_left hk (div_nonneg (Nat.cast_nonneg _) pm.le)).trans_eq ?_
    field_simp
  constructor
  · have hk : ∑ l, |t l| ≤ (h:ℚ) * m := by
      suffices ∀ l, |t l| ≤ m by
        simpa using Finset.sum_le_sum (s:=Finset.univ) (fun l _ ↦ this l)
      intro l
      have l1 : (1:ℚ) ≤ m := by exact_mod_cast hm
      have l2 := (Finset.single_le_sum (f:=fun k ↦ (((Pi.single j 1 : Fin h → ℤ) k : ℤ) : ℚ) + b k)
        (fun k _ ↦ nn k) (Finset.mem_univ l)).trans wt
      have l3 : (latticeBasesAndSmallEquations_aux_floor P a l:ℚ) ≤ u (P.J l) := Int.floor_le _
      have l4 : u (P.J l) < (latticeBasesAndSmallEquations_aux_floor P a l:ℚ) + 1 := Int.lt_floor_add_one _
      simp only [t,latticeBasesAndSmallEquations_aux_tail,Pi.add_apply,Int.cast_add]
      rw [abs_le]
      constructor <;> linarith [nn l]
    have lt : |(y i:ℚ)| < (μ U:ℚ) + h * (μ R:ℚ) := by
      change |latticeBasesAndSmallEquations_aux_cast y i| < _
      rw [split,Pi.add_apply]
      exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (small i) (aux h hk))
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at lt
    have bound : (y i).natAbs < μ U + h * μ R := by exact_mod_cast lt
    omega
  · intro zero
    have z : u = 0 := (Submodule.mem_bot ℚ).mp (zero ▸ mem)
    have eq (k) : t k = (((Pi.single j 1 : Fin h → ℤ) k : ℤ) : ℚ) + b k := by
      have l : latticeBasesAndSmallEquations_aux_floor P a k = 0 := by change ⌊u (P.J k)⌋ = 0; simp [z]
      simp [t,z,latticeBasesAndSmallEquations_aux_tail,l]
    have hk : ∑ l, |t l| ≤ (1:ℕ) * (m:ℚ) := by
      simp only [eq,abs_of_nonneg (nn _),Nat.cast_one,one_mul]
      exact wt
    rw [z,zero_add] at split
    have lt : |(y i:ℚ)| ≤ μ R := by
      change |latticeBasesAndSmallEquations_aux_cast y i| ≤ _
      rw [split]
      simpa using aux 1 hk
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at lt
    exact_mod_cast lt

private def latticeBasesAndSmallEquations_aux_enum (r : ℕ) : (D : ℕ) → Fin ((r+1)^D) → Fin r → ℤ
  | 0, _ => 0
  | D+1, i =>
    let p := finProdFinEquiv.symm (i.cast (pow_succ (r+1) D))
    fun k ↦ latticeBasesAndSmallEquations_aux_enum r D p.1 k + if k.val = p.2.val then 1 else 0

private theorem latticeBasesAndSmallEquations_aux_enumEq (r D : ℕ) (i : Fin ((r+1)^D)) (j : Fin (r+1)) :
    latticeBasesAndSmallEquations_aux_enum r (D+1) ((finProdFinEquiv (i,j)).cast (pow_succ _ _).symm) =
      fun k ↦ latticeBasesAndSmallEquations_aux_enum r D i k + if k.val = j.val then 1 else 0 := by
  simp [latticeBasesAndSmallEquations_aux_enum]

private theorem latticeBasesAndSmallEquations_aux_enumSpec {D : ℕ} (a : Fin r → ℤ) (ha : 0 ≤ a)
    (hs : ∑ i, a i ≤ (D:ℤ)) : ∃ i, latticeBasesAndSmallEquations_aux_enum r D i = a := by
  induction D generalizing a with
  | zero =>
    refine ⟨⟨0,by simp⟩,?_⟩
    funext k
    simp only [latticeBasesAndSmallEquations_aux_enum,Pi.zero_apply]
    exact le_antisymm (ha k) ((Finset.single_le_sum (f:=a) (fun i _ ↦ ha i)
      (Finset.mem_univ k)).trans (hs.trans_eq (by simp)))
  | succ D ih =>
    by_cases e : ∃ j, 0 < a j
    · obtain ⟨j,hj⟩ := e
      let b := a - (Pi.single j 1 : Fin r → ℤ)
      have hn : 0 ≤ b := by
        intro i
        by_cases eq : i = j
        · subst i; simp [b]; omega
        · simpa [b,eq] using ha i
      have lt : ∑ i, b i ≤ (D:ℤ) := by
        simp only [b,Pi.sub_apply,Finset.sum_sub_distrib]
        simp [Pi.single_apply]
        omega
      obtain ⟨i,hi⟩ := ih b hn lt
      refine ⟨_, (latticeBasesAndSmallEquations_aux_enumEq _ _ i j.castSucc).trans ?_⟩
      funext k
      simp only [hi,b,Pi.sub_apply,Pi.single_apply,Fin.val_castSucc,Fin.val_inj]
      split <;> omega
    · push Not at e
      obtain ⟨i,hi⟩ := ih a ha ((Finset.sum_nonpos (fun i _ ↦ e i)).trans (by positivity))
      refine ⟨_,(latticeBasesAndSmallEquations_aux_enumEq _ _ i (Fin.last r)).trans ?_⟩
      funext k
      simp [hi,k.isLt.ne]

private theorem latticeBasesAndSmallEquations_aux_enumSum (r D : ℕ) (i : Fin ((r+1)^D)) :
    0 ≤ latticeBasesAndSmallEquations_aux_enum r D i ∧ ∑ k, latticeBasesAndSmallEquations_aux_enum r D i k ≤ (D:ℤ) := by
  induction D with
  | zero => simp [latticeBasesAndSmallEquations_aux_enum]
  | succ D ih =>
    obtain ⟨⟨p,q⟩,e⟩ := finProdFinEquiv.surjective (i.cast (pow_succ _ _))
    have hi : i = (finProdFinEquiv (p,q)).cast (pow_succ _ _).symm := by rw [e]; rfl
    rw [hi,latticeBasesAndSmallEquations_aux_enumEq]
    obtain ⟨hn,hs⟩ := ih p
    constructor
    · intro k
      exact add_nonneg (hn k) (by split <;> simp)
    · rw [Finset.sum_add_distrib,Int.natCast_succ]
      apply add_le_add hs
      by_cases hq : q.val < r
      · let j : Fin r := ⟨q.val,hq⟩
        simp [show ∀ k : Fin r, k.val = q.val ↔ k = j from fun k ↦ @Fin.val_inj r k j]
      · simp [show ∀ k : Fin r, k.val ≠ q.val from fun k ↦ by omega]

private def latticeBasesAndSmallEquations_aux_count (D r h : ℕ) := ((r+1)^D * (h+1)^D) * (D + h*D + 1)

private def latticeBasesAndSmallEquations_aux_a {D r h : ℕ} (i : Fin (latticeBasesAndSmallEquations_aux_count D r h)) :=
  latticeBasesAndSmallEquations_aux_enum r D (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1

private def latticeBasesAndSmallEquations_aux_b {D r h : ℕ} (i : Fin (latticeBasesAndSmallEquations_aux_count D r h)) :=
  latticeBasesAndSmallEquations_aux_enum h D (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2

private def latticeBasesAndSmallEquations_aux_limit {D r h : ℕ} (i : Fin (latticeBasesAndSmallEquations_aux_count D r h)) :=
  (finProdFinEquiv.symm i).2.val

variable {D : ℕ}

private def latticeBasesAndSmallEquations_aux_point (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) (i : Fin (latticeBasesAndSmallEquations_aux_count D r h)) :=
  latticeBasesAndSmallEquations_aux_form P j (latticeBasesAndSmallEquations_aux_a i) (latticeBasesAndSmallEquations_aux_b i)

private def latticeBasesAndSmallEquations_aux_score (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) (i : Fin (latticeBasesAndSmallEquations_aux_count D r h)) :=
  fun k ↦ ((latticeBasesAndSmallEquations_aux_tail P j (latticeBasesAndSmallEquations_aux_a i) (latticeBasesAndSmallEquations_aux_b i) k):ℚ) -
    (P.X *ᵥ latticeBasesAndSmallEquations_aux_cast (latticeBasesAndSmallEquations_aux_a i)) (P.J k)

private def latticeBasesAndSmallEquations_aux_valid (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) (i : Fin (latticeBasesAndSmallEquations_aux_count D r h)) :=
  (∀ k, k < j → latticeBasesAndSmallEquations_aux_score P j i k = 0) ∧ 0 < latticeBasesAndSmallEquations_aux_score P j i j ∧
  ∀ l, ∃ m : Fin (latticeBasesAndSmallEquations_aux_limit i + latticeBasesAndSmallEquations_aux_limit i + 1), latticeBasesAndSmallEquations_aux_point P j i l = (m.val:ℚ) - latticeBasesAndSmallEquations_aux_limit i

private def latticeBasesAndSmallEquations_aux_min (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) (i : Fin (latticeBasesAndSmallEquations_aux_count D r h)) :=
  latticeBasesAndSmallEquations_aux_valid P j i ∧ ∀ k : Fin (latticeBasesAndSmallEquations_aux_count D r h), latticeBasesAndSmallEquations_aux_valid P j k →
    latticeBasesAndSmallEquations_aux_score P j i j ≤ latticeBasesAndSmallEquations_aux_score P j k j ∧
    (latticeBasesAndSmallEquations_aux_score P j i j = latticeBasesAndSmallEquations_aux_score P j k j → latticeBasesAndSmallEquations_aux_limit i ≤ latticeBasesAndSmallEquations_aux_limit k)

omit [Fintype E] in
private theorem latticeBasesAndSmallEquations_aux_ident (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) (i : Fin (latticeBasesAndSmallEquations_aux_count D r h))
    (y : E → ℤ) (eq : latticeBasesAndSmallEquations_aux_point P j i = latticeBasesAndSmallEquations_aux_cast y) :
    y ∈ lattice R ∧ latticeBasesAndSmallEquations_aux_theta P y = latticeBasesAndSmallEquations_aux_score P j i := by
  have ee : latticeBasesAndSmallEquations_aux_cast y ∘ Sum.elim P.I P.J =
      latticeBasesAndSmallEquations_aux_cast (Sum.elim (latticeBasesAndSmallEquations_aux_a i) (latticeBasesAndSmallEquations_aux_tail P j (latticeBasesAndSmallEquations_aux_a i) (latticeBasesAndSmallEquations_aux_b i))) := by
    rw [← eq]
    change P.C.submatrix (Sum.elim P.I P.J) id *ᵥ _ = _
    rw [P.big.2,one_mulVec]
  constructor
  · change latticeBasesAndSmallEquations_aux_cast y ∈ R
    apply P.big.1.2.le
    rw [← range_mulVecLin]
    exact ⟨_,eq⟩
  · have e : latticeBasesAndSmallEquations_aux_cast (y ∘ P.I) = latticeBasesAndSmallEquations_aux_cast (latticeBasesAndSmallEquations_aux_a i) := funext fun k ↦ congrFun ee (.inl k)
    ext k
    change latticeBasesAndSmallEquations_aux_cast y (P.J k) - (P.X *ᵥ latticeBasesAndSmallEquations_aux_cast (y ∘ P.I)) _ = _
    rw [e,show latticeBasesAndSmallEquations_aux_cast y (P.J k) = _ from congrFun ee (.inr k)]
    rfl

omit [Fintype E] in
private theorem latticeBasesAndSmallEquations_aux_cell (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h) (i : Fin (latticeBasesAndSmallEquations_aux_count D r h))
    (hi : latticeBasesAndSmallEquations_aux_valid P j i) :
    ∃ y, latticeBasesAndSmallEquations_aux_point P j i = latticeBasesAndSmallEquations_aux_cast y ∧ latticeBasesAndSmallEquations_aux_pivot P j y ∧
      latticeBasesAndSmallEquations_aux_theta P y = latticeBasesAndSmallEquations_aux_score P j i ∧ ∀ l, (y l).natAbs ≤ latticeBasesAndSmallEquations_aux_limit i := by
  choose m hm using hi.2.2
  let y := fun l ↦ ((m l).val : ℤ) - latticeBasesAndSmallEquations_aux_limit i
  have eq : latticeBasesAndSmallEquations_aux_point P j i = latticeBasesAndSmallEquations_aux_cast y := by ext l; simp [hm,latticeBasesAndSmallEquations_aux_cast,y]
  obtain ⟨hy,hq⟩ := latticeBasesAndSmallEquations_aux_ident P j i y eq
  refine ⟨y,eq,⟨hy,?_,?_⟩,hq,?_⟩
  · rw [hq]; exact hi.1
  · rw [hq]; exact hi.2.1
  · intro l
    have := (m l).isLt
    unfold y
    omega

private def latticeBasesAndSmallEquations_aux_cap (U R : RationalSpace E) (h : ℕ) :=
  if U = ⊥ then μ R else μ U - 1 + h * μ R

private theorem latticeBasesAndSmallEquations_aux_complete (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h)
    (hu : μ U ≤ D) (hr : μ R ≤ D) (x : E → ℤ) (hx : latticeBasesAndSmallEquations_aux_pivot P j x) :
    ∃ i : Fin (latticeBasesAndSmallEquations_aux_count D r h), latticeBasesAndSmallEquations_aux_valid P j i ∧
      latticeBasesAndSmallEquations_aux_score P j i j ≤ latticeBasesAndSmallEquations_aux_theta P x j ∧ latticeBasesAndSmallEquations_aux_limit i = latticeBasesAndSmallEquations_aux_cap U R h := by
  obtain ⟨a,b,y,ha,hb,eq,hy,le⟩ := latticeBasesAndSmallEquations_aux_shorten P j x hx
  have sz := latticeBasesAndSmallEquations_aux_bound P j a b ha hb y eq
  have da := (latticeBasesAndSmallEquations_aux_bounds U _ _ P.base).2.1.trans hu
  have db := (latticeBasesAndSmallEquations_aux_bounds R _ _ P.big).2.1.trans hr
  obtain ⟨u,rfl⟩ := latticeBasesAndSmallEquations_aux_enumSpec (D:=D) a ha.1 (ha.2.le.trans (Int.ofNat_le.mpr da))
  obtain ⟨v,rfl⟩ := latticeBasesAndSmallEquations_aux_enumSpec (D:=D) b hb.1 (hb.2.le.trans (Int.ofNat_le.mpr db))
  have bd : latticeBasesAndSmallEquations_aux_cap U R h < D + h*D + 1 := by
    have := Nat.mul_le_mul_left h hr
    unfold latticeBasesAndSmallEquations_aux_cap
    split <;> omega
  let i : Fin (latticeBasesAndSmallEquations_aux_count D r h) :=
    finProdFinEquiv (finProdFinEquiv (u,v), (⟨_,bd⟩ : Fin (D+h*D+1)))
  have hi : latticeBasesAndSmallEquations_aux_point P j i = latticeBasesAndSmallEquations_aux_cast y := by
    simpa [latticeBasesAndSmallEquations_aux_point,latticeBasesAndSmallEquations_aux_a,latticeBasesAndSmallEquations_aux_b,i] using eq
  have ec : latticeBasesAndSmallEquations_aux_limit i = latticeBasesAndSmallEquations_aux_cap U R h := by simp [latticeBasesAndSmallEquations_aux_limit,i]
  have he := (latticeBasesAndSmallEquations_aux_ident P j i y hi).2
  refine ⟨i,⟨?_,?_,?_⟩,?_,ec⟩
  · rw [← he]; exact hy.2.1
  · rw [← he]; exact hy.2.2
  · intro l
    have hl : (y l).natAbs ≤ latticeBasesAndSmallEquations_aux_limit i := by
      rw [ec,latticeBasesAndSmallEquations_aux_cap]
      split
      · exact (sz l).2 ‹_›
      · exact (sz l).1
    refine ⟨⟨(y l + latticeBasesAndSmallEquations_aux_limit i).toNat,by omega⟩,?_⟩
    rw [hi]
    change (y l:ℚ) = ((y l + latticeBasesAndSmallEquations_aux_limit i).toNat : ℚ) - _
    exact_mod_cast (show y l = ((y l + latticeBasesAndSmallEquations_aux_limit i).toNat : ℤ) - latticeBasesAndSmallEquations_aux_limit i by omega)
  · rw [← he]; exact le

private theorem latticeBasesAndSmallEquations_aux_choose (P : latticeBasesAndSmallEquations_aux_flag U R r h) (j : Fin h)
    (hu : μ U ≤ D) (hr : μ R ≤ D) : ∃ i : Fin (latticeBasesAndSmallEquations_aux_count D r h), latticeBasesAndSmallEquations_aux_min P j i := by
  obtain ⟨x,hx⟩ := latticeBasesAndSmallEquations_aux_start P j
  obtain ⟨i,hi,_⟩ := latticeBasesAndSmallEquations_aux_complete P j hu hr x hx
  let S := Finset.univ.filter (fun k : Fin (latticeBasesAndSmallEquations_aux_count D r h) ↦ latticeBasesAndSmallEquations_aux_valid P j k)
  have mem (k) : k ∈ S ↔ latticeBasesAndSmallEquations_aux_valid P j k := by simp [S]
  obtain ⟨z,hz,min⟩ := Finset.exists_min_image S (fun k ↦ latticeBasesAndSmallEquations_aux_score P j k j) ⟨i,(mem _).mpr hi⟩
  let T := S.filter fun k ↦ latticeBasesAndSmallEquations_aux_score P j k j = latticeBasesAndSmallEquations_aux_score P j z j
  obtain ⟨a,ha,least⟩ := Finset.exists_min_image T latticeBasesAndSmallEquations_aux_limit
    ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨ma,ea⟩ := Finset.mem_filter.mp ha
  refine ⟨a,(mem _).mp ma,fun k hk ↦
    ⟨ea.le.trans (min k ((mem _).mpr hk)), fun e ↦ ?_⟩⟩
  exact least k (Finset.mem_filter.mpr ⟨(mem _).mpr hk,e.symm.trans ea⟩)

private theorem latticeBasesAndSmallEquations_aux_build (P : latticeBasesAndSmallEquations_aux_flag U R r (finrank ℚ R - finrank ℚ U))
    (hu : μ U ≤ D) (hr : μ R ≤ D)
    (f : Fin (finrank ℚ R - finrank ℚ U) →
      Fin (latticeBasesAndSmallEquations_aux_count D r (finrank ℚ R - finrank ℚ U))) (hf : ∀ j, latticeBasesAndSmallEquations_aux_min P j (f j)) :
    ∃ Y, SmallExtension U R Y ∧ ∀ j, latticeBasesAndSmallEquations_aux_point P j (f j) = (overQ Y).col j := by
  choose y eq p ht bounds using fun j ↦ latticeBasesAndSmallEquations_aux_cell P j (f j) (hf j).1
  let Y := Matrix.of fun i j ↦ y j i
  have opt (j) : latticeBasesAndSmallEquations_aux_best P j (y j) := by
    refine ⟨p j, fun z hz ↦ ?_⟩
    obtain ⟨k,hk,le,_⟩ := latticeBasesAndSmallEquations_aux_complete P j hu hr z hz
    rw [ht]; exact ((hf j).2 k hk).1.trans le
  have bound (i j) : (y j i).natAbs ≤ latticeBasesAndSmallEquations_aux_cap U R (finrank ℚ R - finrank ℚ U) := by
    obtain ⟨k,hk,le,e⟩ := latticeBasesAndSmallEquations_aux_complete P j hu hr _ (p j)
    rw [ht] at le
    exact (bounds j i).trans (((hf j).2 k hk).2 (le_antisymm ((hf j).2 k hk).1 le) |>.trans_eq e)
  refine ⟨Y,latticeBasesAndSmallEquations_aux_cert P Y opt ?_ ?_, eq⟩
  · intro i j
    refine (bound i j).trans ?_
    unfold latticeBasesAndSmallEquations_aux_cap
    split
    · exact (Nat.le_mul_of_pos_left (μ R) (Nat.zero_lt_of_lt j.isLt)).trans (Nat.le_add_left ..)
    · exact le_rfl
  · intro e i j
    exact (bound i j).trans_eq (ite_eq_left e)

private def latticeBasesAndSmallEquations_aux_sec (R : RationalSpace E) (I : Fin r → E) :=
  R ⊓ LinearMap.ker (read ℚ I)

private theorem latticeBasesAndSmallEquations_aux_sectionDim (sub : U ≤ R) {I : Fin r → E} {X : Matrix E (Fin r) ℚ}
    (hx : Chart U I X) : finrank ℚ (latticeBasesAndSmallEquations_aux_sec R I) = finrank ℚ R - finrank ℚ U := by
  have sup : U ⊔ latticeBasesAndSmallEquations_aux_sec R I = R := by
    refine le_antisymm (sup_le sub inf_le_left) ?_
    intro y hy
    let x := X *ᵥ (y ∘ I)
    have mem : x ∈ U := by
      apply hx.1.2.le
      rw [← range_mulVecLin]
      exact ⟨_,rfl⟩
    refine Submodule.mem_sup.mpr ⟨x,mem,y-x,⟨R.sub_mem hy (sub mem),?_⟩,add_sub_cancel ..⟩
    change y ∘ I - X.submatrix I id *ᵥ (y ∘ I) = 0
    rw [hx.2,one_mulVec,sub_self]
  have inf : U ⊓ latticeBasesAndSmallEquations_aux_sec R I = ⊥ := by
    apply eq_bot_iff.mpr
    intro x h
    have zero : x ∘ I = 0 := h.2.2
    rw [Submodule.mem_bot, ← latticeBasesAndSmallEquations_aux_read hx h.1,zero,mulVec_zero]
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U (latticeBasesAndSmallEquations_aux_sec R I)
  rw [sup,inf,finrank_bot] at dim
  omega

private def latticeBasesAndSmallEquations_aux_pair (sub : U ≤ R) {I : Fin r → E} {J : Fin h → E}
    {X : Matrix E (Fin r) ℚ} {M : Matrix E (Fin h) ℚ}
    (hx : Chart U I X) (hm : Chart (latticeBasesAndSmallEquations_aux_sec R I) J M) : latticeBasesAndSmallEquations_aux_flag U R r h where
  sub := sub
  I := I
  J := J
  X := X
  C := (X - M * X.submatrix J id).fromCols M
  base := hx
  big := by
    let C := (X - M * X.submatrix J id).fromCols M
    have mem (v) : M *ᵥ v ∈ latticeBasesAndSmallEquations_aux_sec R I := by
      apply hm.1.2.le
      rw [← range_mulVecLin]
      exact ⟨v,rfl⟩
    have a (i) : (X - M * X.submatrix J id).col i = X.col i - M *ᵥ (X.col i ∘ J) := by
      ext k; rfl
    have identity : C.submatrix (Sum.elim I J) id = 1 := by
      ext i j
      rw [Matrix.one_apply]
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          have e : (M *ᵥ (X.col j ∘ J)) (I i) = 0 :=
            congrFun (show read ℚ I _ = 0 from (mem (X.col j ∘ J)).2) i
          change (X - M * X.submatrix J id).col j (I i) = _
          rw [a,Pi.sub_apply,e,sub_zero]
          change X.submatrix I id i j = _
          rw [hx.2]; simp [Matrix.one_apply]
        | inr j =>
          have mj := hm.1.2.le (Submodule.subset_span (Set.mem_range_self j))
          have e : M (I i) j = 0 := congrFun (show read ℚ I (M.col j) = 0 from mj.2) i
          simpa using! e
      | inr i =>
        cases j with
        | inl j =>
          change (X - M * X.submatrix J id).col j (J i) = _
          rw [a,Pi.sub_apply]
          change X.col j (J i) - (M.submatrix J id *ᵥ (X.col j ∘ J)) i = _
          rw [hm.2,one_mulVec]; simp
        | inr j =>
          change M.submatrix J id i j = _
          rw [hm.2]; simp [Matrix.one_apply]
    have ind : LinearIndependent ℚ C.col := by
      rw [← mulVec_injective_iff]
      intro x y e
      have eq : C.submatrix (Sum.elim I J) id *ᵥ x = C.submatrix (Sum.elim I J) id *ᵥ y :=
        congrArg (· ∘ Sum.elim I J) e
      rwa [identity,one_mulVec,one_mulVec] at eq
    refine ⟨⟨ind,Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_⟩,identity⟩
    · rintro _ ⟨i|i,rfl⟩
      · change (X - M * X.submatrix J id).col i ∈ R
        rw [a]
        exact R.sub_mem (sub (hx.1.2.le (Submodule.subset_span (Set.mem_range_self i)))) (mem _).1
      · exact (hm.1.2.le (Submodule.subset_span (Set.mem_range_self i))).1
    · have ds := latticeBasesAndSmallEquations_aux_sectionDim sub hx
      rw [← hm.1.2,finrank_span_eq_card hm.1.1,← hx.1.2,finrank_span_eq_card hx.1.1] at ds
      rw [finrank_span_eq_card ind,Fintype.card_sum]
      omega

private theorem latticeBasesAndSmallEquations_aux_any (L : RationalSpace E) :
    ∃ (I : Fin (finrank ℚ L) → E), ∃ X, Chart L I X := by
  obtain ⟨A,ha⟩ := Cap.exists_presentation L
  have f : IntegralBasis Aᵀ L := ha
  obtain ⟨I,hI⟩ := (GroupConstrainedIP.MinorBounds.independent_iff_square _).mp f.1
  exact ⟨_,_,chartsAndSmallBases_aux_chart L Aᵀ I f hI⟩

private theorem latticeBasesAndSmallEquations_aux_ex (sub : U ≤ R) : ∃ Y, SmallExtension U R Y := by
  obtain ⟨I,X,hx⟩ := latticeBasesAndSmallEquations_aux_any U
  have ex : ∃ (J : Fin (finrank ℚ R - finrank ℚ U) → E), ∃ M, Chart (latticeBasesAndSmallEquations_aux_sec R I) J M := by
    rw [← latticeBasesAndSmallEquations_aux_sectionDim sub hx]
    exact latticeBasesAndSmallEquations_aux_any (latticeBasesAndSmallEquations_aux_sec R I)
  obtain ⟨J,M,hm⟩ := ex
  let P := latticeBasesAndSmallEquations_aux_pair sub hx hm
  have u := le_max_left (μ U) (μ R)
  have v := le_max_right (μ U) (μ R)
  choose f hf using fun j ↦ latticeBasesAndSmallEquations_aux_choose P j u v
  obtain ⟨Y,ok,_⟩ := latticeBasesAndSmallEquations_aux_build P u v f hf
  exact ⟨Y,ok⟩

section

open GroupSFM

variable {Ω : Type} {G : Env Ω} {n r h : Ω → ℕ}

private theorem latticeBasesAndSmallEquations_aux_pow (D : ℕ) (hr : SP G (fun i ↦ .idx (r i))) :
    SP G (fun i ↦ .idx ((r i+1)^D)) := by
  induction D with
  | zero => simpa using Run.one G
  | succ D ih => exact (ih.mul (hr.add (Run.one G))).congr fun i ↦ by rw [pow_succ]

private theorem latticeBasesAndSmallEquations_aux_enumCode (D : ℕ) {x : ∀ i, Fin ((r i+1)^D)}
    (hr : SP G (fun i ↦ .idx (r i))) (hx : SP G (fun i ↦ .idx (x i).val)) :
    SP G (fun i ↦ .rats (latticeBasesAndSmallEquations_aux_cast (latticeBasesAndSmallEquations_aux_enum (r i) D (x i)))) := by
  induction D with
  | zero => exact hr.vector fun W _ _ ↦ (Run.zeroQ W).congr fun _ ↦ by simp [latticeBasesAndSmallEquations_aux_cast,latticeBasesAndSmallEquations_aux_enum]
  | succ D ih =>
    let p := fun i ↦ finProdFinEquiv.symm ((x i).cast (pow_succ (r i+1) D))
    have hy : SP G (fun i ↦ .idx ((x i).cast (pow_succ (r i+1) D)).val) := hx
    have a := (hr.add (Run.one G)).unpackRow (latticeBasesAndSmallEquations_aux_pow D hr) hy
    have b := (hr.add (Run.one G)).unpackVertex (latticeBasesAndSmallEquations_aux_pow D hr) hy
    have old := ih (x:=fun i ↦ (p i).1) a
    refine hr.vector fun V l j ↦ ?_
    have add := (j.eq (b.pull l)).iteQ (Run.oneQ V) (Run.zeroQ V)
    refine (((old.pull l).entry j).addQ add).congr fun i ↦ ?_
    simp only [latticeBasesAndSmallEquations_aux_enum,latticeBasesAndSmallEquations_aux_cast,p,Int.cast_add,apply_ite Int.cast,Int.cast_zero,Int.cast_one]

private theorem latticeBasesAndSmallEquations_aux_index {x : ∀ i, Fin (latticeBasesAndSmallEquations_aux_count D (r i) (h i))}
    (hr : SP G (fun i ↦ .idx (r i))) (hh : SP G (fun i ↦ .idx (h i)))
    (hx : SP G (fun i ↦ .idx (x i).val)) :
    SP G (fun i ↦ .rats (latticeBasesAndSmallEquations_aux_cast (latticeBasesAndSmallEquations_aux_a (x i)))) ∧
      SP G (fun i ↦ .rats (latticeBasesAndSmallEquations_aux_cast (latticeBasesAndSmallEquations_aux_b (x i)))) ∧
      SP G (fun i ↦ .idx (latticeBasesAndSmallEquations_aux_limit (x i))) := by
  have size := ((Run.const G D).add (hh.mul (Run.const G D))).add (Run.one G)
  have a := latticeBasesAndSmallEquations_aux_pow D hr
  have b := latticeBasesAndSmallEquations_aux_pow D hh
  have p := size.unpackRow (a.mul b) hx
  exact ⟨latticeBasesAndSmallEquations_aux_enumCode D hr (b.unpackRow a p), latticeBasesAndSmallEquations_aux_enumCode D hh (b.unpackVertex a p),
    size.unpackVertex (a.mul b) hx⟩

private theorem latticeBasesAndSmallEquations_aux_round (C : ℕ) {v : Ω → ℚ} (data : SP G (fun i ↦ .rat (v i)))
    (bd : ∀ i, |v i| ≤ C) : SP G (fun i ↦ .rat (⌊v i⌋:ℚ)) := by
  let test := fun i (k : Fin (C+C+1)) ↦
    (k.val:ℚ) - C ≤ v i ∧ v i < (k.val:ℚ) - C + 1
  have eq (i k) : test i k ↔ ((k.val:ℤ) - C) = ⌊v i⌋ := by
    rw [eq_comm,Int.floor_eq_iff]
    simp [test]
  have ex (i) : ∃ k, test i k := by
    obtain ⟨lo,hi⟩ := abs_le.mp (bd i)
    have h₁ : -(C:ℤ) ≤ ⌊v i⌋ := Int.le_floor.mpr (by simp [lo])
    have h₂ : ⌊v i⌋ ≤ (C:ℤ) := Int.floor_le_floor hi |>.trans_eq (by simp)
    refine ⟨⟨(⌊v i⌋ + C).toNat,by omega⟩,(eq _ _).mpr ?_⟩
    simp only; omega
  have w : SP G (fun i ↦ .idx (pick (ex i)).val) := by
    refine (Run.const G (C+C+1)).selectIndex (R:=test) ex fun V l k ↦ ?_
    have a := k.castQ.subQ (Run.const V C).castQ
    exact (a.leQ (data.pull l)).conj ((data.pull l).ltQ (a.addQ (Run.oneQ V)))
  refine (w.castQ.subQ (Run.const G C).castQ).congr fun i ↦ ?_
  rw [← (eq _ _).mp (pick_spec (ex i))]
  simp

variable {A B : ∀ i, RationalSpace (Fin (n i))} {P : ∀ i, latticeBasesAndSmallEquations_aux_flag (A i) (B i) (r i) (h i)}

private structure latticeBasesAndSmallEquations_aux_known (G : Env Ω) (P : ∀ i, latticeBasesAndSmallEquations_aux_flag (A i) (B i) (r i) (h i)) (D : ℕ) : Prop where
  rank : SP G (fun i ↦ .idx (r i))
  cols : SP G (fun i ↦ .indices fun k ↦ ((P i).J k).val)
  X : SP G (fun i ↦ .mat (P i).X)
  left : SP G (fun i ↦ .mat ((P i).C.submatrix id Sum.inl))
  right : SP G (fun i ↦ .mat ((P i).C.submatrix id Sum.inr))
  cap : ∀ i, μ (A i) ≤ D

private theorem latticeBasesAndSmallEquations_aux_pull (g : latticeBasesAndSmallEquations_aux_known G P D) {Ω' : Type} {W : Env Ω'} {f : Ω' → Ω}
    (l : Lift W G f) : latticeBasesAndSmallEquations_aux_known W (fun i ↦ P (f i)) D :=
  ⟨g.rank.pull l,g.cols.pull l,g.X.pull l,g.left.pull l,g.right.pull l,fun i ↦ g.cap (f i)⟩

private theorem latticeBasesAndSmallEquations_aux_codes (g : latticeBasesAndSmallEquations_aux_known G P D) {j : ∀ i, Fin (h i)}
    {x : ∀ i, Fin (latticeBasesAndSmallEquations_aux_count D (r i) (h i))}
    (hj : SP G (fun i ↦ .idx (j i).val)) (hx : SP G (fun i ↦ .idx (x i).val)) :
    SP G (fun i ↦ .rats (latticeBasesAndSmallEquations_aux_point (P i) (j i) (x i))) ∧
      SP G (fun i ↦ .rats (latticeBasesAndSmallEquations_aux_score (P i) (j i) (x i))) ∧
      SP G (fun i ↦ .idx (latticeBasesAndSmallEquations_aux_limit (x i))) := by
  obtain ⟨a,b,m⟩ := latticeBasesAndSmallEquations_aux_index (x:=x) g.rank g.cols.len hx
  let v := fun i ↦ ((P i).X *ᵥ latticeBasesAndSmallEquations_aux_cast (latticeBasesAndSmallEquations_aux_a (x i))) ∘ (P i).J
  have sp : SP G (fun i ↦ .rats (v i)) := (g.X.mulVec a).vectorSelect g.cols
  have bd (i) (k) : |v i k| ≤ ((D*D:ℕ):ℚ) := by
    obtain ⟨hd,_,hu⟩ := latticeBasesAndSmallEquations_aux_bounds _ _ _ (P i).base
    have l (t) : |(P i).X ((P i).J k) t| * ((1:ℕ):ℚ) ≤ D := by
      refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (abs_nonneg _))
        ((hu _ _).trans (Nat.cast_le.mpr (g.cap i)))
    refine (latticeBasesAndSmallEquations_aux_est _ _ (by decide : 0 < 1) l).trans ?_
    rw [Nat.cast_one,div_one,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs : 0 ≤ latticeBasesAndSmallEquations_aux_a (x i) ∧ ∑ t, latticeBasesAndSmallEquations_aux_a (x i) t ≤ (D:ℤ) := latticeBasesAndSmallEquations_aux_enumSum _ _ _
    have nn (t) : (0:ℚ) ≤ latticeBasesAndSmallEquations_aux_a (x i) t := by exact_mod_cast (show 0 ≤ latticeBasesAndSmallEquations_aux_a (x i) t from hs.1 t)
    simp only [latticeBasesAndSmallEquations_aux_cast,abs_of_nonneg (nn _)]
    exact_mod_cast hs.2
  have tail : SP G (fun i ↦ .rats (latticeBasesAndSmallEquations_aux_cast (latticeBasesAndSmallEquations_aux_tail (P i) (j i) (latticeBasesAndSmallEquations_aux_a (x i)) (latticeBasesAndSmallEquations_aux_b (x i))))) := by
    refine sp.len.vector fun V l k ↦ ?_
    have f := latticeBasesAndSmallEquations_aux_round (D*D) ((sp.pull l).entry k) (fun i ↦ bd i.1 i.2)
    have one := (k.eq (hj.pull l)).iteQ (Run.oneQ V) (Run.zeroQ V)
    refine ((f.addQ one).addQ ((b.pull l).entry k)).congr fun i ↦ ?_
    simp [latticeBasesAndSmallEquations_aux_cast,latticeBasesAndSmallEquations_aux_tail,Pi.single_apply,latticeBasesAndSmallEquations_aux_floor,v,Fin.val_inj,apply_ite Int.cast]
  refine ⟨?_,?_,m⟩
  · have left := g.left.mulVec a
    have right := g.right.mulVec tail
    refine left.len.vector fun V l k ↦ ?_
    refine (((left.pull l).entry k).addQ ((right.pull l).entry k)).congr fun i ↦ ?_
    simp [latticeBasesAndSmallEquations_aux_point,latticeBasesAndSmallEquations_aux_form,mulVec,dotProduct,Fintype.sum_sum_type,latticeBasesAndSmallEquations_aux_cast]
  · exact sp.len.vector fun _ l k ↦ ((tail.pull l).entry k).subQ ((sp.pull l).entry k)

private theorem latticeBasesAndSmallEquations_aux_validCode (g : latticeBasesAndSmallEquations_aux_known G P D) {j : ∀ i, Fin (h i)}
    {x : ∀ i, Fin (latticeBasesAndSmallEquations_aux_count D (r i) (h i))}
    (hj : SP G (fun i ↦ .idx (j i).val)) (hx : SP G (fun i ↦ .idx (x i).val)) :
    SP G (fun i ↦ .bit (decide (latticeBasesAndSmallEquations_aux_valid (P i) (j i) (x i)))) := by
  obtain ⟨y,t,m⟩ := latticeBasesAndSmallEquations_aux_codes g hj hx
  have prev := t.len.all (R:=fun i k ↦ k < j i → latticeBasesAndSmallEquations_aux_score (P i) (j i) (x i) k = 0)
    fun V l k ↦ ((k.lt (hj.pull l)).iff (B:=fun i ↦ i.2 < j i.1) fun _ ↦ Iff.rfl).imp
      (((t.pull l).entry k).eqQ (Run.zeroQ V))
  have ints := y.len.all (R:=fun i q ↦ ∃ z : Fin (latticeBasesAndSmallEquations_aux_limit (x i) + latticeBasesAndSmallEquations_aux_limit (x i) + 1),
      latticeBasesAndSmallEquations_aux_point (P i) (j i) (x i) q = (z.val:ℚ) - latticeBasesAndSmallEquations_aux_limit (x i)) (by
    intro V l k
    have count := ((m.add m).add (Run.one G)).pull l
    refine count.any fun W f z ↦ ?_
    exact ((((y.pull l).entry k).pull f).eqQ (z.castQ.subQ (m.pull (f.trans l)).castQ)))
  exact (prev.conj (((Run.zeroQ G).ltQ (t.entry hj)).conj ints)).iff fun _ ↦ Iff.rfl

private theorem latticeBasesAndSmallEquations_aux_pick (g : latticeBasesAndSmallEquations_aux_known G P D) {j : ∀ i, Fin (h i)}
    (hj : SP G (fun i ↦ .idx (j i).val)) (hr : ∀ i, μ (B i) ≤ D) :
    SP G (fun i ↦ .rats (latticeBasesAndSmallEquations_aux_point (P i) (j i)
      (pick (latticeBasesAndSmallEquations_aux_choose (P i) (j i) (g.cap i) (hr i))))) := by
  have count : SP G (fun i ↦ .idx (latticeBasesAndSmallEquations_aux_count D (r i) (h i))) :=
    ((latticeBasesAndSmallEquations_aux_pow D g.rank).mul (latticeBasesAndSmallEquations_aux_pow D g.cols.len)).mul
      (((Run.const G D).add (g.cols.len.mul (Run.const G D))).add (Run.one G))
  have val : SP G (fun i ↦ .idx (pick (latticeBasesAndSmallEquations_aux_choose (P i) (j i) (g.cap i) (hr i))).val) := by
    refine count.selectIndex (R:=fun i ↦ latticeBasesAndSmallEquations_aux_min (P i) (j i)) _ fun V l x ↦ ?_
    obtain ⟨_,s,b⟩ := latticeBasesAndSmallEquations_aux_codes (latticeBasesAndSmallEquations_aux_pull g l) (hj.pull l) x
    have test := (count.pull l).all (R:=fun i k ↦ latticeBasesAndSmallEquations_aux_valid (P i.1) (j i.1) k →
        latticeBasesAndSmallEquations_aux_score (P i.1) (j i.1) i.2 (j i.1) ≤ latticeBasesAndSmallEquations_aux_score (P i.1) (j i.1) k (j i.1) ∧
        (latticeBasesAndSmallEquations_aux_score (P i.1) (j i.1) i.2 (j i.1) = latticeBasesAndSmallEquations_aux_score (P i.1) (j i.1) k (j i.1) →
          latticeBasesAndSmallEquations_aux_limit i.2 ≤ latticeBasesAndSmallEquations_aux_limit k)) (by
      intro W f k
      have h' := hj.pull (f.trans l)
      have g' := latticeBasesAndSmallEquations_aux_pull g (f.trans l)
      obtain ⟨_,t,c⟩ := latticeBasesAndSmallEquations_aux_codes g' h' k
      have u := (s.pull f).entry h'
      have v := t.entry h'
      exact (latticeBasesAndSmallEquations_aux_validCode g' h' k).imp ((u.leQ v).conj ((u.eqQ v).imp ((b.pull f).le c))))
    exact ((latticeBasesAndSmallEquations_aux_validCode (latticeBasesAndSmallEquations_aux_pull g l) (hj.pull l) x).conj test).iff fun _ ↦ Iff.rfl
  exact (latticeBasesAndSmallEquations_aux_codes g hj val).1

private theorem latticeBasesAndSmallEquations_aux_chartCode {M : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℚ}
    (data : SP G (fun i ↦ .mat (M i))) (hw : SP G (fun i ↦ .idx (r i)))
    (span : ∀ i, Submodule.span ℚ (Set.range (M i).col) = A i) :
    ∃ (I : ∀ i, Fin (finrank ℚ (A i)) → Fin (n i))
      (X : ∀ i, Matrix (Fin (n i)) (Fin (finrank ℚ (A i))) ℚ),
      SP G (fun i ↦ .indices fun j ↦ (I i j).val) ∧ SP G (fun i ↦ .mat (X i)) ∧
      ∀ i, Chart (A i) (I i) (X i) := by
  let k := fun i ↦ finrank ℚ (A i)
  have rank (i) : (M i)ᵀ.rank = k i := by
    rw [rank_transpose,rank_eq_finrank_span_cols,span]
  let J := fun i ↦ IP.Greedy.order (M i)ᵀ ∅ (rank i)
  let H := fun i ↦ (M i).submatrix id (J i)
  have ind (i) : LinearIndependent ℚ (H i).col :=
    (IP.Greedy.order_spec (M i)ᵀ ∅ (rank i)).2
  have hs (i) : Submodule.span ℚ (Set.range (H i).col) = A i := by
    refine Submodule.eq_of_le_of_finrank_le (le_trans (Submodule.span_mono ?_) (span i).le) ?_
    · rintro _ ⟨j,rfl⟩; exact ⟨J i j,rfl⟩
    · rw [finrank_span_eq_card (ind i),Fintype.card_fin]
  have col (i) : (H i).rank = k i := by
    rw [rank_eq_finrank_span_cols,hs]
  let I := fun i ↦ IP.Greedy.order (H i) ∅ (col i)
  let W := fun i ↦ (H i).submatrix (I i) id
  have nz (i) : (W i).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_row_iff_isUnit]
    exact (IP.Greedy.order_spec (H i) ∅ (col i)).2
  let X := fun i ↦ H i * (W i)⁻¹
  have keys := (data.transposed hw).greedyOrder hw.empty rank
  have h := data.pickColumns (C:=J) keys
  have piv := h.greedyOrder h.len.empty col
  refine ⟨I,X,piv,h.matrixMul ((h.pickRows (R:=I) piv).invertQ nz) piv.len,fun i ↦ ?_⟩
  have e : (X i).submatrix (I i) id = 1 := by
    unfold X
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,submatrix_id_id]
    exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (nz i))
  have li : LinearIndependent ℚ (X i).col :=
    (GroupConstrainedIP.MinorBounds.independent_iff_square _).mpr
      ⟨I i,by rw [e,det_one];exact one_ne_zero⟩
  refine ⟨⟨li, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩,e⟩
  · apply le_trans _ (hs i).le
    rw [← range_mulVecLin,← range_mulVecLin]
    rintro _ ⟨v,rfl⟩
    exact ⟨_,mulVec_mulVec v (H i) (W i)⁻¹⟩
  · rw [finrank_span_eq_card li,Fintype.card_fin]

private theorem latticeBasesAndSmallEquations_aux_sub {M N : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℚ}
    (hr : SP G (fun i ↦ .idx (r i))) (m : SP G (fun i ↦ .mat (M i)))
    (b : SP G (fun i ↦ .mat (N i))) : SP G (fun i ↦ .mat (M i - N i)) := by
  refine m.len.vec fun _ l a ↦ (hr.pull l).vector fun _ k c ↦ ?_
  exact ((((m.pull l).line a).pull k).entry c).subQ ((((b.pull l).line a).pull k).entry c)

private theorem latticeBasesAndSmallEquations_aux_residual {m s r : ℕ} {U R : RationalSpace (Fin m)}
    {X : Matrix (Fin m) (Fin r) ℚ} {I : Fin r → Fin m} (sub : U ≤ R) (hx : Chart U I X)
    {V : Matrix (Fin m) (Fin s) ℚ} (hv : Submodule.span ℚ (Set.range V.col) = R) :
    Submodule.span ℚ (Set.range (V - X * V.submatrix I id).col) = latticeBasesAndSmallEquations_aux_sec R I := by
  rw [← range_mulVecLin] at hv ⊢
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    rw [mulVecLin_apply,sub_mulVec,← mulVec_mulVec]
    have h : X *ᵥ (V.submatrix I id *ᵥ w) ∈ U := by
      apply hx.1.2.le
      rw [← range_mulVecLin]
      exact ⟨_,rfl⟩
    refine ⟨R.sub_mem (hv.le ⟨w,rfl⟩) (sub h),?_⟩
    change V.submatrix I id *ᵥ w - X.submatrix I id *ᵥ (V.submatrix I id *ᵥ w) = 0
    rw [hx.2,one_mulVec,sub_self]
  · rintro ⟨h,k⟩
    obtain ⟨w,rfl⟩ := hv.ge h
    change V.submatrix I id *ᵥ w = 0 at k
    exact ⟨w,by rw [mulVecLin_apply,mulVecLin_apply,sub_mulVec,← mulVec_mulVec,
      k,mulVec_zero,sub_zero]⟩

private theorem latticeBasesAndSmallEquations_aux_finish (g : latticeBasesAndSmallEquations_aux_known G P D)
    (cap : ∀ i, μ (B i) ≤ D)
    (dim : ∀ i, h i = finrank ℚ (B i) - finrank ℚ (A i)) :
    ∃ Y : ∀ i, Matrix (Fin (n i)) (Fin (finrank ℚ (B i) - finrank ℚ (A i))) ℤ,
      SP G (fun i ↦ .integerMatrix (Y i)) ∧ ∀ i, SmallExtension (A i) (B i) (Y i) := by
  have e := funext dim
  clear dim
  subst h
  let f := fun i j ↦ pick (latticeBasesAndSmallEquations_aux_choose (P i) j (g.cap i) (cap i))
  choose Y ok eq using fun i ↦ latticeBasesAndSmallEquations_aux_build (P i) (g.cap i) (cap i) (f i)
    (fun j ↦ pick_spec (latticeBasesAndSmallEquations_aux_choose (P i) j (g.cap i) (cap i)))
  have tr : SP G (fun i ↦ .mat (overQ (Y i))ᵀ) := by
    refine g.cols.len.vec fun V l j ↦ ?_
    exact (latticeBasesAndSmallEquations_aux_pick (latticeBasesAndSmallEquations_aux_pull g l) j (fun i ↦ cap i.1)).congr fun i ↦
      congrArg Value.rats (eq i.1 i.2)
  exact ⟨Y,tr.transposed g.X.len,ok⟩

private theorem latticeBasesAndSmallEquations_aux_run {s : Ω → ℕ}
    {Φ : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℤ} {Ψ : ∀ i, Matrix (Fin (n i)) (Fin (s i)) ℤ}
    (sub : ∀ i, A i ≤ B i) (ha : ∀ i, IntegralBasis (Φ i) (A i))
    (hb : ∀ i, IntegralBasis (Ψ i) (B i)) (hu : ∀ i, μ (A i) ≤ D) (hr : ∀ i, μ (B i) ≤ D)
    (ca : SP G (fun i ↦ .integerMatrix (Φ i))) (cb : SP G (fun i ↦ .integerMatrix (Ψ i))) :
    ∃ Y : ∀ i, Matrix (Fin (n i)) (Fin (finrank ℚ (B i) - finrank ℚ (A i))) ℤ,
      SP G (fun i ↦ .integerMatrix (Y i)) ∧ ∀ i, SmallExtension (A i) (B i) (Y i) := by
  have a : SP G (fun i ↦ .mat (overQ (Φ i))) := ca
  have b : SP G (fun i ↦ .mat (overQ (Ψ i))) := cb
  have ar : SP G (fun i ↦ .idx (r i)) := a.matrixRank.congr fun i ↦ by
    rw [rank_eq_finrank_span_cols,finrank_span_eq_card (ha i).1,Fintype.card_fin]
  have br : SP G (fun i ↦ .idx (s i)) := b.matrixRank.congr fun i ↦ by
    rw [rank_eq_finrank_span_cols,finrank_span_eq_card (hb i).1,Fintype.card_fin]
  obtain ⟨I,X,hI,hX,p⟩ := latticeBasesAndSmallEquations_aux_chartCode (A:=A) a ar fun i ↦ (ha i).2
  have residual := latticeBasesAndSmallEquations_aux_sub br b (hX.matrixMul (b.pickRows (R:=I) hI) br)
  obtain ⟨J,M,hJ,hM,q⟩ := latticeBasesAndSmallEquations_aux_chartCode (A:=fun i ↦ latticeBasesAndSmallEquations_aux_sec (B i) (I i))
    residual br (fun i ↦ latticeBasesAndSmallEquations_aux_residual (sub i) (p i) (hb i).2)
  have known : latticeBasesAndSmallEquations_aux_known G (fun i ↦ latticeBasesAndSmallEquations_aux_pair (sub i) (p i) (q i)) D :=
    ⟨hI.len,hJ,hX,latticeBasesAndSmallEquations_aux_sub hI.len hX (hM.matrixMul (hX.pickRows (R:=J) hJ) hI.len),hM,hu⟩
  exact latticeBasesAndSmallEquations_aux_finish known hr (fun i ↦ latticeBasesAndSmallEquations_aux_sectionDim (sub i) (p i))

private theorem latticeBasesAndSmallEquations_aux_perp {Φ : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℤ}
    (ha : ∀ i, IntegralBasis (Φ i) (A i)) (hu : ∀ i, μ (A i) ≤ D)
    (ca : SP G (fun i ↦ .integerMatrix (Φ i))) :
    ∃ (s : Ω → ℕ) (Y : ∀ i, Matrix (Fin (n i)) (Fin (s i)) ℤ),
      SP G (fun i ↦ .integerMatrix (Y i)) ∧ ∀ i, IntegralBasis (Y i) (dual (A i)) := by
  have a : SP G (fun i ↦ .mat (overQ (Φ i))) := ca
  have ar : SP G (fun i ↦ .idx (r i)) := a.matrixRank.congr fun i ↦ by
    rw [rank_eq_finrank_span_cols,finrank_span_eq_card (ha i).1,Fintype.card_fin]
  have span (i) : row (Φ i)ᵀ = A i := (ha i).2
  obtain ⟨_,Q,_,hq,ok⟩ := chartsAndSmallBases_aux_rows (D:=D) (H:=fun i ↦ (Φ i)ᵀ)
    a.len (a.transposed ar) (fun i ↦ (ha i).1) (fun i ↦ (span i).symm ▸ hu i)
  obtain ⟨s,Y,m,good⟩ := chartsAndSmallBases_aux_compress hq
  refine ⟨s,fun i ↦ (Y i)ᵀ,Run.transposed (A:=fun i ↦ overQ (Y i)) m a.len,
    fun i ↦ ⟨(good i).1,?_⟩⟩
  change row (Y i) = Binary.dual (A i)
  rw [(good i).2.1,← span i,← (ok i).2.1]
  change Cap.rowSpace (Q i) = Binary.dual (LinearMap.ker ((Q i).map (Int.castRingHom ℚ)).mulVecLin)
  rw [← Cap.dual_rowSpace,Binary.dual_dual]

end

private theorem latticeBasesAndSmallEquations_aux_rows {n r s : ℕ} (W : Matrix (Fin n) (Fin s) ℤ)
    (F : Matrix (Fin r) (Fin n) ℤ) (e : r = s) (he : ∀ i, F.row i = W.col (i.cast e)) :
    Value.integerMatrix Wᵀ = Value.integerMatrix F := by
  subst s
  exact congrArg Value.integerMatrix (show Wᵀ = F from Matrix.ext fun i j ↦ (congrFun (he i) j).symm)

private structure latticeBasesAndSmallEquations_aux_task (D : ℕ) where
  n : ℕ
  r : ℕ
  s : ℕ
  U : RationalSpace (Fin n)
  R : RationalSpace (Fin n)
  Φ : Matrix (Fin n) (Fin r) ℤ
  Ψ : Matrix (Fin n) (Fin s) ℤ
  sub : U ≤ R
  first : IntegralBasis Φ U
  second : IntegralBasis Ψ R
  small : μ U ≤ D
  big : μ R ≤ D

end

/-- Lemma 2.7 (Lattice bases and equations with small entries). Extend a lattice
basis by small vectors, with a sharper bound from zero, and cut out a subspace by
small equations inducing a surjection on lattices and the stated congruence test.
For the computation take Z = U, since either can be any subspace of R. Only integral
bases of the rational spaces are supplied. The output gives the new columns and F. -/
theorem latticeBasesAndSmallEquations :
    (∀ {E : Type} [Fintype E] (U R : RationalSpace E), U ≤ R →
      (∃ Y, SmallExtension U R Y) ∧ (∃ F, SmallEquations U R F)) ∧
    ∀ D : ℕ, 1 ≤ D → ∃ (q : Program) (d e : ℕ),
      ∀ {n r s : ℕ} (U R : RationalSpace (Fin n))
        (Φ : Matrix (Fin n) (Fin r) ℤ) (Ψ : Matrix (Fin n) (Fin s) ℤ),
        U ≤ R → IntegralBasis Φ U → IntegralBasis Ψ R → μ U ≤ D → μ R ≤ D →
        StrongRun q d e (n + r + s) (.pair (.integerMatrix Φ) (.integerMatrix Ψ)) fun out ↦
          ∃ Y F, SmallExtension U R Y ∧ SmallEquations U R F ∧
            out = .pair (.integerMatrix Y) (.integerMatrix F) := by
  constructor
  · intro E _ U R sub
    obtain ⟨Y,hY⟩ := latticeBasesAndSmallEquations_aux_ex (U:=dual R) (R:=dual U) (Binary.dual_antitone sub)
    obtain ⟨F,hF,_⟩ := latticeBasesAndSmallEquations_aux_dual U R hY
    exact ⟨latticeBasesAndSmallEquations_aux_ex sub,F,hF⟩
  · intro D _
    let Ω := latticeBasesAndSmallEquations_aux_task D
    let N := fun i : Ω ↦ i.n + i.r + i.s
    let src := fun i : Ω ↦ Value.pair (.integerMatrix i.Φ) (.integerMatrix i.Ψ)
    have hn : Time N (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold N; omega
    have hr : Time N (fun i ↦ i.r) := Small.base.mono fun i ↦ by unfold N; omega
    have hs : Time N (fun i ↦ i.s) := Small.base.mono fun i ↦ by unfold N; omega
    have w : Time N (fun i ↦ (src i).words) :=
      WordCost.pair (WordCost.vec hn (WordCost.vec (hr.pull Sigma.fst) (.const 1)))
        (WordCost.vec hn (WordCost.vec (hs.pull Sigma.fst) (.const 1)))
    let G := GroupConstrainedIP.Certificates.make N src w
    have a : SP G src := Run.arg G
    have first := fun i : Ω ↦ i.first
    have second := fun i : Ω ↦ i.second
    obtain ⟨Y,hy,good⟩ := latticeBasesAndSmallEquations_aux_run (G:=G) (D:=D) (fun i : Ω ↦ i.sub) first second
      (fun i ↦ i.small) (fun i ↦ i.big) a.fst a.snd
    obtain ⟨s,M,m,hM⟩ := latticeBasesAndSmallEquations_aux_perp (G:=G) (D:=D) second (fun i ↦ i.big) a.snd
    obtain ⟨r,H,b,hH⟩ := latticeBasesAndSmallEquations_aux_perp (G:=G) (D:=D) first (fun i ↦ i.small) a.fst
    have sub (i : Ω) : dual i.R ≤ dual i.U := Binary.dual_antitone i.sub
    obtain ⟨Z,hz,hZ⟩ := latticeBasesAndSmallEquations_aux_run (G:=G) (D:=D) sub hM hH
      (fun i ↦ (latticeBasesAndDuality i.R).2.2.1.le.trans i.big)
      (fun i ↦ (latticeBasesAndDuality i.U).2.2.1.le.trans i.small) m b
    choose F ok eq using fun i : Ω ↦ latticeBasesAndSmallEquations_aux_dual i.U i.R (hZ i)
    have raw : SP G (fun i ↦ .mat (overQ (Z i))) := hz
    have count : SP G (fun i ↦ .idx (finrank ℚ (dual i.U) - finrank ℚ (dual i.R))) :=
      raw.matrixRank.congr fun i ↦ by
        have ind := (latticeBasesAndSmallEquations_aux_extend ((hZ i).2.1 _ (Classical.choose_spec (latticeBasesAndSmallEquations_aux_basis (dual i.R))))).1.1
        have hi : LinearIndependent ℚ (overQ (Z i)).col := ind.comp Sum.inr Sum.inr_injective
        rw [rank_eq_finrank_span_cols,finrank_span_eq_card hi,Fintype.card_fin]
    have out : SP G (fun i ↦ .integerMatrix (F i)) :=
      (raw.transposed count).congr fun i ↦ latticeBasesAndSmallEquations_aux_rows _ _ (latticeBasesAndSmallEquations_aux_dim i.U i.R).symm (eq i)
    obtain ⟨q,t,run,ht,e,hb⟩ := Seed.Integral.simulated ((hy.both out).integer (fun _ ↦ rfl))
    obtain ⟨d,hd⟩ := ht.bound
    refine ⟨.code q,d,e,?_⟩
    intro n r s U R Φ Ψ sub hu hr small big
    let i : Ω := ⟨n,r,s,U,R,Φ,Ψ,sub,hu,hr,small,big⟩
    exact ⟨t i,_,.code (run i),(Seed.Integral.noCalls (run i)).1,hd i,
      hb i (start (src i)).width (le_max_right _ _),Y i,F i,good i,ok i,rfl⟩

end GroupOptimization.DeltaModularIP
end
