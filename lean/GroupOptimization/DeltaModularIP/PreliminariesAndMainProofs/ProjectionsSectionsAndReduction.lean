import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ChartsAndSmallBases
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.LatticeBasesAndDuality
import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.ProjectionsSectionsAndReductionHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

section

variable {p : ℕ} [Fact p.Prime]

omit [Fintype E] in
private def projectionsSectionsAndReduction_aux_reduce (p : ℕ) (L : RationalSpace E) :
    lattice L →+ reduction p L where
  toFun z := ⟨fun i ↦ (z.val i : ZMod p), z.val, z.property, rfl⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem projectionsSectionsAndReduction_aux_upper (p : ℕ) [Fact p.Prime]
    (L : RationalSpace E) : finrank (ZMod p) (reduction p L) ≤ finrank ℚ L := by
  let f : ModN (lattice L) p →ₗ[ZMod p] reduction p L :=
    ModN.liftEquiv'.symm ⟨projectionsSectionsAndReduction_aux_reduce p L, by
      intro z
      simp [← Nat.cast_smul_eq_nsmul (ZMod p)]⟩
  have surj : Function.Surjective f := by
    rintro ⟨_,z,hz,rfl⟩
    exact ⟨ModN.mkQ p (⟨z,hz⟩ : lattice L),rfl⟩
  let b := Free.chooseBasis ℤ (lattice L)
  refine (LinearMap.finrank_le_finrank_of_surjective surj).trans_eq ?_
  rw [finrank_eq_card_basis (ModN.basis b), finrank_eq_card_basis
    (Saturation.rationalBasis (L := L) b)]

private theorem projectionsSectionsAndReduction_aux_column (L : RationalSpace E) (x : E → ℚ)
    (hx : x ∈ L) (h : ∀ i, (x i).den.Coprime p) :
    (fun i ↦ reduceRat p (x i)) ∈ reduction p L := by
  let d := ∏ i, (x i).den
  have hd : (d : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_fintype_prod_left_iff.mpr h)).ne_zero
  have dv (i) : (x i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using dv
  let z := fun i ↦ (k i : ℤ) * (x i).num
  apply ((reduction p L).smul_mem_iff hd).mp
  refine ⟨z, ?_, ?_⟩
  · have eq : (fun i ↦ (z i : ℚ)) = (d : ℚ) • x := by
      funext i
      simp only [z, Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul, hk i, Nat.cast_mul]
      rw [mul_comm _ (k i : ℚ), mul_assoc, ← Rat.den_mul_eq_num]
    change (fun i ↦ (z i : ℚ)) ∈ L
    rw [eq]
    exact L.smul_mem _ hx
  · funext i
    have hi := ((ZMod.isUnit_iff_coprime _ _).mpr (h i)).ne_zero
    simp only [z, Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul, hk i, Nat.cast_mul,
      reduceRat]
    rw [mul_comm _ (k i : ZMod p), mul_assoc, mul_div_cancel₀ _ hi]

private theorem projectionsSectionsAndReduction_aux_chart (L : RationalSpace E)
    (I : Fin s ↪ E) (Φ : Matrix E (Fin s) ℚ) (c : Chart L I Φ)
    (ok : PrimeToDenominators p Φ) :
    let A := Φ.map (reduceRat p)
    LinearIndependent (ZMod p) A.col ∧
      Submodule.span (ZMod p) (Set.range A.col) = reduction p L := by
  intro A
  have iden : A.submatrix I id = 1 := by
    change (Φ.submatrix I id).map (reduceRat p) = 1
    rw [c.2]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, reduceRat]
  have hi : LinearIndependent (ZMod p) A.col := by
    rw [← mulVec_injective_iff]
    intro x y e
    have he : A.submatrix I id *ᵥ x = A.submatrix I id *ᵥ y := congrArg (· ∘ I) e
    rwa [iden, one_mulVec, one_mulVec] at he
  refine ⟨hi, Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact projectionsSectionsAndReduction_aux_column L (Φ.col i)
      (c.1.2.le (Submodule.subset_span ⟨i,rfl⟩)) (fun j ↦ ok j i)
  · rw [finrank_span_eq_card hi]
    refine (projectionsSectionsAndReduction_aux_upper p L).trans_eq ?_
    rw [← c.1.2, finrank_span_eq_card c.1.1]

omit [Fintype E] in
private theorem projectionsSectionsAndReduction_aux_basis (L : RationalSpace E)
    (I : Fin s ↪ E) {Φ : Matrix E (Fin s) ℚ} (c : Chart L I Φ) :
    BasisSet L (Set.range I) := by
  constructor
  · intro x y h
    have e : x.val ∘ I = y.val ∘ I := funext fun i ↦ congrFun h ⟨I i, Set.mem_range_self i⟩
    exact Subtype.ext ((chartsAndSmallBases_aux_read L I Φ c x.property).symm.trans
      ((congrArg (Φ *ᵥ ·) e).trans (chartsAndSmallBases_aux_read L I Φ c y.property)))
  · intro y
    let v := fun i ↦ y ⟨I i, Set.mem_range_self i⟩
    have mem : Φ *ᵥ v ∈ L := by
      rw [← c.1.2, ← range_mulVecLin]
      exact ⟨v,rfl⟩
    refine ⟨⟨_,mem⟩,?_⟩
    funext ⟨_,i,rfl⟩
    change (Φ.submatrix I id *ᵥ v) i = v i
    rw [c.2, one_mulVec]

private theorem projectionsSectionsAndReduction_aux_exists (p : ℕ) [Fact p.Prime]
    (L : RationalSpace E) : ∃ I : Fin (finrank ℚ L) ↪ E, PrimeChart p L I := by
  let b : Basis (Fin (finrank ℚ L)) ℤ (lattice L) :=
    (finBasis ℤ (Saturation.integralPoints L)).reindex
      (finCongr (Saturation.finrank_integralPoints L))
  let Φ := Matrix.of fun i j ↦ (b j).val i
  obtain ⟨_,hc,hπ,_⟩ := (latticeBasesAndDuality L).1 b
  have hp := (Fact.out : p.Prime)
  have ex : ∃ I, ¬ p ∣ magnitude Φᵀ I := by
    by_contra! all
    have : p ∣ content Φᵀ := Finset.dvd_gcd fun i _ ↦ all i
    exact hp.not_dvd_one (hc ▸ this)
  obtain ⟨I,nd⟩ := ex
  have nz : Cap.magnitude Φᵀ I ≠ 0 := fun h ↦ nd (show p ∣ Cap.magnitude Φᵀ I by rw [h]; exact dvd_zero _)
  let f : Fin (finrank ℚ L) ↪ E := ⟨I,Cap.injective_of_magnitude_ne_zero nz⟩
  have hΦ : IntegralBasis Φ L := Intersection.presents_rows b
  have det : ((overQ Φ).submatrix I id).det ≠ 0 := by
    change (Φᵀ.submatrix id I).det.natAbs ≠ 0 at nz
    rw [← transpose_submatrix, det_transpose] at nz
    have h := Int.cast_ne_zero (α := ℚ) |>.mpr (Int.natAbs_ne_zero.mp nz)
    rw [Int.cast_det] at h
    exact h
  have hs := projectionsSectionsAndReduction_aux_basis L f
    (chartsAndSmallBases_aux_chart L Φ I hΦ det)
  obtain ⟨X,hX,ratio,_⟩ := chartsAndSmallBases.1 L Φ f hΦ hs
  refine ⟨f, hs, X, hX, ?_⟩
  intro j i
  rw [ratio, ← Rat.divInt_eq_div]
  apply Nat.Coprime.of_dvd_left (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd _ _) |>.trans ?_)
  · exact (hp.coprime_iff_not_dvd.mpr nd).symm
  · rw [hπ, magnitude, ← transpose_submatrix, det_transpose]
    exact dvd_refl _

private theorem projectionsSectionsAndReduction_aux_dim (p : ℕ) [Fact p.Prime]
    (L : RationalSpace E) : finrank (ZMod p) (reduction p L) = finrank ℚ L := by
  obtain ⟨I,_,Φ,hΦ,hp⟩ := projectionsSectionsAndReduction_aux_exists p L
  obtain ⟨hi,h⟩ := projectionsSectionsAndReduction_aux_chart L I Φ hΦ hp
  rw [← h, finrank_span_eq_card hi, Fintype.card_fin]

omit [Fintype E] in
private theorem projectionsSectionsAndReduction_aux_proj (p : ℕ) [Fact p.Prime] (L : RationalSpace E) (X : Set E) :
    proj (reduction p L) X ≤ reduction p (proj L X) := by
  rintro _ ⟨_, ⟨z,hz,rfl⟩,rfl⟩
  exact ⟨fun i ↦ z i, ⟨_,hz,rfl⟩, rfl⟩

omit [Fintype E] in
private theorem projectionsSectionsAndReduction_aux_lift (L : RationalSpace E) (S : Set E)
    (z : S → ℤ) (hz : z ∈ lattice (sect L S)) :
    ∃ y ∈ lattice (L ⊓ LinearMap.ker (read ℚ (Subtype.val : ↥(Sᶜ) → E))),
      read ℤ (Subtype.val : S → E) y = z ∧ ∀ i ∈ Sᶜ, y i = 0 := by
  obtain ⟨x, hx, eq⟩ := (show (fun i ↦ (z i : ℚ)) ∈ sect L S from hz)
  let y := fun i ↦ if hi : i ∈ S then z ⟨i,hi⟩ else 0
  have he : (fun i ↦ (y i : ℚ)) = x := by
    funext i
    by_cases h : i ∈ S
    · simp only [y, dite_eq_left h]
      exact (congrFun eq ⟨i,h⟩).symm
    · simp only [y, dite_eq_right h, Int.cast_zero]
      exact (congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,h⟩).symm
  refine ⟨y, ?_, funext fun i ↦ dite_eq_left i.property, fun i hi ↦ dite_eq_right hi⟩
  exact (show (fun i ↦ (y i : ℚ)) ∈ L ⊓ LinearMap.ker (read ℚ (Subtype.val : ↥(Sᶜ) → E))
    from he.symm ▸ hx)

omit [Fintype E] in
private theorem projectionsSectionsAndReduction_aux_sect (p : ℕ) [Fact p.Prime] (L : RationalSpace E) (S : Set E) :
    reduction p (sect L S) ≤ sect (reduction p L) S := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨y,hy,rfl,zero⟩ := projectionsSectionsAndReduction_aux_lift L S z hz
  have mem : (fun i ↦ (y i : ℚ)) ∈ L ⊓ LinearMap.ker (read ℚ (Subtype.val : ↥(Sᶜ) → E)) := hy
  refine ⟨_, ⟨⟨y,mem.1,rfl⟩, LinearMap.mem_ker.mpr ?_⟩, rfl⟩
  funext i
  change (y i : ZMod p) = 0
  rw [zero i i.property, Int.cast_zero]

/-- Reduction followed by the quotient kills the projected lattice. -/
private theorem projectionsSectionsAndReduction_aux_dvd (p : ℕ) [Fact p.Prime]
    (L : RationalSpace E) (X : Set E) :
    p ^ (finrank ℚ (proj L X) - finrank (ZMod p) (proj (reduction p L) X)) ∣
      projectionIndex L X := by
  let V := reduction p (proj L X)
  let U := proj (reduction p L) X
  let W := U.submoduleOf V
  let f : lattice (proj L X) →+ V ⧸ W :=
    W.mkQ.toAddMonoidHom.comp (projectionsSectionsAndReduction_aux_reduce p (proj L X))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨⟨_,z,hz,rfl⟩,rfl⟩ := W.mkQ_surjective y
    exact ⟨⟨z,hz⟩,rfl⟩
  have card : f.ker.index =
      p ^ (finrank ℚ (proj L X) - finrank (ZMod p) U) := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr surj, AddSubgroup.card_top,
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    have dim : finrank (ZMod p) W = finrank (ZMod p) U :=
      (Submodule.submoduleOfEquivOfLe (projectionsSectionsAndReduction_aux_proj p L X)).finrank_eq
    have dimV : finrank (ZMod p) V = finrank ℚ (proj L X) :=
      projectionsSectionsAndReduction_aux_dim p _
    have := W.finrank_quotient_add_finrank
    congr 1
    omega
  rw [← card]
  apply AddSubgroup.index_dvd_of_le
  rintro ⟨x,hx⟩ (h : x ∈ (lattice L).map (read ℤ (Subtype.val : X → E)))
  obtain ⟨z,hz,rfl⟩ := h
  apply (Submodule.Quotient.mk_eq_zero W).mpr
  exact ⟨_, ⟨z,hz,rfl⟩,rfl⟩

private theorem projectionsSectionsAndReduction_aux_minor {E' : Type} [Fintype E']
    (L : RationalSpace E) (L' : RationalSpace E') (h : CoordinateMinor L L') : μ L' ≤ μ L := by
  obtain ⟨Y,f,rfl⟩ := h
  let e := Equiv.ofInjective f f.injective
  have eq : (sect L Yᶜ).map (read ℚ f) =
      Replication.copies (proj (sect L Yᶜ) (Set.range f)) e := by
    rw [Replication.copies, proj, ← Submodule.map_comp]
    rfl
  rw [eq, μ_eq_rho, Replication.rho_copies e.surjective]
  exact (Cap.rho_project_le _ _).trans (Cap.rho_section_le _ _)

end

omit [Fintype E] in
private theorem projectionsSectionsAndReduction_aux_tail {R A B : Type} [CommRing R]
    (v : A ⊕ B → E → R) (U : Submodule R (E → R)) (X : Set E)
    (h : Submodule.span R (Set.range v) = U)
    (zero : ∀ i (j : X), v (.inl i) j = 0) :
    Submodule.span R (Set.range fun i (j : X) ↦ v (.inr i) j) =
      U.map (read R (Subtype.val : X → E)) := by
  rw [← h, Submodule.map_span, ← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨.inr i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i|i,rfl⟩
    · have hz : (read R (Subtype.val : X → E) ∘ v) (.inl i) = 0 := funext (zero i)
      rw [hz]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨i,rfl⟩

omit [Fintype E] in
private def projectionsSectionsAndReduction_aux_iso (L : RationalSpace E) (S : Set E) :
    lattice (L ⊓ LinearMap.ker (read ℚ (Subtype.val : ↥(Sᶜ) → E))) ≃ₗ[ℤ]
      lattice (sect L S) := by
  let Z := L ⊓ LinearMap.ker (read ℚ (Subtype.val : ↥(Sᶜ) → E))
  let f : lattice Z →ₗ[ℤ] lattice (sect L S) :=
    ((read ℤ (Subtype.val : S → E)).comp (lattice Z).subtype).codRestrict _
      fun x ↦ ⟨_,x.property,rfl⟩
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have mem : (fun i ↦ (x.val i : ℚ)) ∈ Z := x.property
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact congrFun (congrArg Subtype.val hx) ⟨i,hi⟩
    exact Int.cast_eq_zero.mp (show (x.val i : ℚ) = 0 from
      congrFun (LinearMap.mem_ker.mp mem.2) ⟨i,hi⟩)
  · intro z
    obtain ⟨y,hy,h,_⟩ := projectionsSectionsAndReduction_aux_lift L S _ z.property
    exact ⟨⟨y,hy⟩,Subtype.ext h⟩

open Saturation Intersection in
private theorem projectionsSectionsAndReduction_aux_product (L : RationalSpace E) (S : Set E) :
    0 < projectionIndex L Sᶜ ∧
      projectionIndex L Sᶜ * μ (proj L Sᶜ) * μ (sect L S) ≤ μ L := by
  let Z := L ⊓ LinearMap.ker (read ℚ (Subtype.val : ↥(Sᶜ) → E))
  let z := finBasis ℤ (integralPoints Z)
  obtain ⟨r,hd,b,hb⟩ := Intersection.extend (show Z ≤ L from inf_le_left) z
  let x : Basis _ ℤ (integralPoints (sect L S)) :=
    z.map (projectionsSectionsAndReduction_aux_iso L S)
  have dim : Fintype.card (Fin r) = finrank ℚ (proj L Sᶜ) := by
    have e := Binary.finrank_map_add_finrank_inf_ker L (read ℚ (Subtype.val : ↥(Sᶜ) → E))
    change finrank ℚ (proj L Sᶜ) + finrank ℚ Z = finrank ℚ L at e
    rw [finrank_integralPoints] at hd
    rw [Fintype.card_fin]
    omega
  let M : Matrix (Fin r) ↥(Sᶜ) ℤ := Matrix.of fun i j ↦ (b (.inr i)).val j
  have zero (i) (j : ↥(Sᶜ)) : (b (.inl i)).val j = 0 := by
    rw [hb]
    have mem : (fun k ↦ ((z i).val k : ℚ)) ∈ Z := (z i).property
    exact Int.cast_eq_zero.mp (show ((z i).val j : ℚ) = 0 from
      congrFun (LinearMap.mem_ker.mp mem.2) j)
  let N := (lattice L).map (read ℤ (Subtype.val : ↥(Sᶜ) → E))
  have span : Submodule.span ℤ (Set.range M.row) = N := by
    refine projectionsSectionsAndReduction_aux_tail ((integralPoints L).subtype ∘ b)
      (lattice L) Sᶜ ?_ zero
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]
    rfl
  have hi : LinearIndependent ℚ (overQ M).row := by
    have eq : Submodule.span ℚ (Set.range (overQ M).row) = proj L Sᶜ :=
      projectionsSectionsAndReduction_aux_tail (display b).row L Sᶜ (display_span b)
        (fun i j ↦ Int.cast_eq_zero.mpr (zero i j))
    rw [linearIndependent_iff_card_eq_finrank_span]
    change _ = finrank ℚ ↥(Submodule.span ℚ _)
    rw [eq, dim]
  have sub : N ≤ lattice (proj L Sᶜ) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,hy,rfl⟩
  obtain ⟨pos,_,J,hJ⟩ := intersectionsAndSums_aux_index _ N sub M span hi dim
  obtain ⟨I,hI⟩ := attains x
  let f := Sum.elim (fun i ↦ (I i).val) (fun j ↦ (J j).val)
  let C := (tail b).submatrix id (fun i ↦ (I i).val)
  have he : (display b).submatrix id f =
      fromBlocks ((display x).submatrix id I) 0 C ((overQ M).submatrix id J) := by
    ext (i | i) (j | j)
    · change ((b (.inl i)).val (I j) : ℚ) = ((x i).val (I j) : ℚ)
      rw [hb]
      rfl
    · exact Int.cast_eq_zero.mpr (zero i (J j))
    · rfl
    · rfl
  have bound := display_bound b f
  rw [he, det_fromBlocks_zero₁₂, abs_mul, display_det, hI, hJ, mul_comm] at bound
  refine ⟨pos, ?_⟩
  simp only [μ_eq_rho]
  exact_mod_cast bound

private theorem projectionsSectionsAndReduction_aux_sum (L : Submodule K (E → K)) (X : Set E) :
    finrank K (sect L Xᶜ) + finrank K (proj L X) = finrank K L := by
  have e := Binary.finrank_sectionSpace_add_finrank_project L Xᶜ
  rw [compl_compl] at e
  exact e

private theorem projectionsSectionsAndReduction_aux_transport (L : RationalSpace E)
    (X Y : Set E) (f : Fintype Y) (g : Fintype ↥(Xᶜ)) (h : Y = X)
    (b : 0 < projectionIndex L Y ∧
      projectionIndex L Y * @μ Y f (proj L Y) * @μ ↥(Xᶜ) g (sect L Xᶜ) ≤ μ L) :
    0 < projectionIndex L X ∧ projectionIndex L X * μ (proj L X) *
      @μ _ (Subtype.fintype (Membership.mem Xᶜ)) (sect L Xᶜ) ≤ μ L := by
  subst Y
  have eq : f = Subtype.fintype (Membership.mem X) := Subsingleton.elim ..
  subst f
  have eg : g = Subtype.fintype (Membership.mem Xᶜ) := Subsingleton.elim ..
  subst g
  exact b

section

open Function Finset GroupConstrainedIP GroupSFM

private abbrev projectionsSectionsAndReduction_aux_state (s n : ℕ) := (Fin s → Fin n) × ℕ

local notation "Pivot" => projectionsSectionsAndReduction_aux_state

variable (H : Matrix (Fin s) (Fin n) ℤ) (p : ℕ) (x : Pivot s n)

/-- Test successive powers of the prime against the pivot and all its single exchanges. -/
private def projectionsSectionsAndReduction_aux_options (i : Fin s) : Finset (Fin n) :=
  {j | ¬ p ^ (x.2 + 1) ∣ magnitude H (update x.1 i j)}

private def projectionsSectionsAndReduction_aux_rows : Finset (Fin s) :=
  {i | (projectionsSectionsAndReduction_aux_options H p x i).Nonempty}

private def projectionsSectionsAndReduction_aux_move : Fin s → Fin n := fun i ↦
  if i ∈ StarCode.step ∅ (projectionsSectionsAndReduction_aux_rows H p x) then
    ForestCode.prefer (x.1 i) (projectionsSectionsAndReduction_aux_options H p x i) else x.1 i

private def projectionsSectionsAndReduction_aux_next : Pivot s n :=
  (projectionsSectionsAndReduction_aux_move H p x, if (projectionsSectionsAndReduction_aux_rows H p x).Nonempty then 0 else x.2 + 1)

private def projectionsSectionsAndReduction_aux_test : Prop := p ^ (x.2 + 1) ∣ magnitude H x.1

private def projectionsSectionsAndReduction_aux_good : Prop :=
  magnitude H x.1 ≠ 0 ∧ p ^ x.2 ∣ magnitude H x.1 ∧
    ∀ i j, p ^ x.2 ∣ magnitude H (update x.1 i j)

private def projectionsSectionsAndReduction_aux_val := (magnitude H x.1).factorization p

private def projectionsSectionsAndReduction_aux_fuel :=
  (projectionsSectionsAndReduction_aux_val H p x + 1)^2 - x.2

private theorem projectionsSectionsAndReduction_aux_step (hp : p.Prime) (good : projectionsSectionsAndReduction_aux_good H p x)
    (test : projectionsSectionsAndReduction_aux_test H p x) :
    projectionsSectionsAndReduction_aux_good H p (projectionsSectionsAndReduction_aux_next H p x) ∧
    projectionsSectionsAndReduction_aux_val H p (projectionsSectionsAndReduction_aux_next H p x) ≤ projectionsSectionsAndReduction_aux_val H p x ∧
    projectionsSectionsAndReduction_aux_fuel H p (projectionsSectionsAndReduction_aux_next H p x) < projectionsSectionsAndReduction_aux_fuel H p x := by
  have le : x.2 + 1 ≤ projectionsSectionsAndReduction_aux_val H p x := (hp.pow_dvd_iff_le_factorization good.1).mp test
  by_cases live : (projectionsSectionsAndReduction_aux_rows H p x).Nonempty
  · let i := (projectionsSectionsAndReduction_aux_rows H p x).min' live
    have hi : i ∈ projectionsSectionsAndReduction_aux_rows H p x := min'_mem _ _
    have opts : (projectionsSectionsAndReduction_aux_options H p x i).Nonempty := (mem_filter.mp hi).2
    let j := (projectionsSectionsAndReduction_aux_options H p x i).min' opts
    have hj : j ∈ projectionsSectionsAndReduction_aux_options H p x i := min'_mem _ _
    have change : projectionsSectionsAndReduction_aux_next H p x = (update x.1 i j, 0) := by
      have picked : StarCode.step ∅ (projectionsSectionsAndReduction_aux_rows H p x) = {i} := by
        rw [StarCode.step, dite_eq_left live]
        rfl
      simp only [projectionsSectionsAndReduction_aux_next, ite_eq_left live, Prod.mk.injEq, and_true]
      funext k
      by_cases eq : k = i
      · subst k
        simp [projectionsSectionsAndReduction_aux_move, picked, ForestCode.prefer, opts, j]
      · simp [projectionsSectionsAndReduction_aux_move, picked, eq]
    have bad : ¬ p ^ (x.2 + 1) ∣ magnitude H (update x.1 i j) := (mem_filter.mp hj).2
    have nz : magnitude H (update x.1 i j) ≠ 0 := fun h ↦ bad (by rw [h]; exact dvd_zero _)
    have lt : projectionsSectionsAndReduction_aux_val H p (projectionsSectionsAndReduction_aux_next H p x) < x.2 + 1 := by
      rw [change]
      exact lt_of_not_ge (fun h ↦ bad ((hp.pow_dvd_iff_le_factorization nz).mpr h))
    refine ⟨?_, by omega, ?_⟩
    · rw [change]
      exact ⟨nz, by simp, by simp⟩
    · unfold projectionsSectionsAndReduction_aux_fuel
      have h := Nat.pow_le_pow_left (show projectionsSectionsAndReduction_aux_val H p (projectionsSectionsAndReduction_aux_next H p x) + 1 ≤
        projectionsSectionsAndReduction_aux_val H p x by omega) 2
      have h' : (projectionsSectionsAndReduction_aux_val H p x + 1)^2 = (projectionsSectionsAndReduction_aux_val H p x)^2 + 2 * projectionsSectionsAndReduction_aux_val H p x + 1 := by ring
      omega
  · have change : projectionsSectionsAndReduction_aux_next H p x = (x.1, x.2 + 1) := by
      simp only [projectionsSectionsAndReduction_aux_next, ite_eq_right live, Prod.mk.injEq, and_true]
      funext i
      simp [projectionsSectionsAndReduction_aux_move, StarCode.step, live]
    rw [change]
    refine ⟨⟨good.1, test, ?_⟩, le_rfl, ?_⟩
    · intro i j
      by_contra bad
      exact live ⟨i, mem_filter.mpr ⟨mem_univ _, ⟨j, mem_filter.mpr ⟨mem_univ _,bad⟩⟩⟩⟩
    · have h := Nat.le_self_pow (by decide : 2 ≠ 0) (projectionsSectionsAndReduction_aux_val H p x + 1)
      simp only [projectionsSectionsAndReduction_aux_fuel, projectionsSectionsAndReduction_aux_val] at *
      omega

private theorem projectionsSectionsAndReduction_aux_done (L : RationalSpace (Fin n)) (hp : p.Prime)
    (basis : IntegralBasis Hᵀ L) (good : projectionsSectionsAndReduction_aux_good H p x) (stop : ¬ projectionsSectionsAndReduction_aux_test H p x) :
    ∃ f : Fin s ↪ Fin n, PrimeChart p L f ∧ x.1 = f := by
  have valid : OddPivot.valid H x.1 := by
    have d : (H.submatrix id x.1).det.natAbs ≠ 0 := good.1
    rw [Int.natAbs_ne_zero, ← Int.cast_ne_zero (α := ℚ), Int.cast_det] at d
    exact d
  let f : Fin s ↪ Fin n := ⟨x.1,Cap.injective_of_magnitude_ne_zero good.1⟩
  let A := OddPivot.chart H x.1
  have chart : Chart L f Aᵀ := by
    have eq : Aᵀ = overQ Hᵀ * ((overQ Hᵀ).submatrix f id)⁻¹ := by
      unfold A OddPivot.chart
      rw [transpose_mul, transpose_nonsing_inv]
      rfl
    rw [eq]
    apply chartsAndSmallBases_aux_chart _ _ _ basis
    change (((overQ H).submatrix id x.1)ᵀ).det ≠ 0
    rw [det_transpose]
    exact valid
  refine ⟨f, ⟨projectionsSectionsAndReduction_aux_basis L f chart, Aᵀ, chart, ?_⟩, rfl⟩
  intro j i
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have cop : Nat.Coprime p (A i j).num.natAbs := ((A i j).reduced.of_dvd_right h).symm
  have eq : magnitude H x.1 * (A i j).num.natAbs =
      magnitude H (update x.1 i j) * (A i j).den := by
    have e := congrArg (Cap.content H * ·) ((OddPivot.ratio H x.1 valid).2 i j)
    rw [← mul_assoc, ← mul_assoc, Cap.content_mul_normalized, Cap.content_mul_normalized] at e
    exact e
  apply stop
  rw [projectionsSectionsAndReduction_aux_test, ← (cop.pow_left (x.2 + 1)).dvd_mul_right, eq, pow_succ]
  exact Nat.mul_dvd_mul (good.2.2 i j) h

end

section

open Function GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program
local notation "Pivot" => projectionsSectionsAndReduction_aux_state

private theorem projectionsSectionsAndReduction_aux_trace (H : Matrix (Fin s) (Fin n) ℤ)
    (p : ℕ) (hp : p.Prime) (x : Pivot s n) (good : projectionsSectionsAndReduction_aux_good H p x) :
    ∃ (m : ℕ) (f : ℕ → Pivot s n), f 0 = x ∧ m ≤ projectionsSectionsAndReduction_aux_fuel H p x ∧
      (∀ j ≤ m, projectionsSectionsAndReduction_aux_good H p (f j) ∧ p ^ (f j).2 ≤ magnitude H x.1 ∧
        (projectionsSectionsAndReduction_aux_test H p (f j) ↔ j < m)) ∧
      ∀ j, f (j+1) = projectionsSectionsAndReduction_aux_next H p (f j) := by
  let f := fun j ↦ (projectionsSectionsAndReduction_aux_next H p)^[j] x
  have succ (j) : f (j+1) = projectionsSectionsAndReduction_aux_next H p (f j) := iterate_succ_apply' _ _ _
  have spec (j) (yes : ∀ k < j, projectionsSectionsAndReduction_aux_test H p (f k)) :
      projectionsSectionsAndReduction_aux_good H p (f j) ∧ projectionsSectionsAndReduction_aux_val H p (f j) ≤ projectionsSectionsAndReduction_aux_val H p x ∧
        projectionsSectionsAndReduction_aux_fuel H p (f j) + j ≤ projectionsSectionsAndReduction_aux_fuel H p x := by
    induction j with
    | zero => exact ⟨good,le_rfl,le_rfl⟩
    | succ j ih =>
      obtain ⟨a,b,c⟩ := ih fun k hk ↦ yes k (by omega)
      obtain ⟨d,e,g⟩ := projectionsSectionsAndReduction_aux_step _ _ _ hp a (yes j (by omega))
      rw [succ]
      exact ⟨d,e.trans b,by omega⟩
  have stop : ∃ j, ¬ projectionsSectionsAndReduction_aux_test H p (f j) := by
    by_contra! all
    have := (spec (projectionsSectionsAndReduction_aux_fuel H p x + 1) fun k _ ↦ all k).2.2
    omega
  let m := Nat.find stop
  have yes (k) (hk : k < m) : projectionsSectionsAndReduction_aux_test H p (f k) := not_not.mp (Nat.find_min stop hk)
  have no : ¬ projectionsSectionsAndReduction_aux_test H p (f m) := Nat.find_spec stop
  refine ⟨m,f,rfl,(Nat.le_add_left ..).trans (spec m yes).2.2,?_,succ⟩
  intro j hj
  obtain ⟨a,b,_⟩ := spec j fun k hk ↦ yes k (hk.trans_le hj)
  have k := (hp.pow_dvd_iff_le_factorization a.1).mp a.2.1
  refine ⟨a, Nat.le_of_dvd (Nat.pos_of_ne_zero good.1)
    ((hp.pow_dvd_iff_le_factorization good.1).mpr (k.trans b)), ?_, yes j⟩
  intro h
  exact lt_of_le_of_ne hj fun e ↦ no (e ▸ h)

private def projectionsSectionsAndReduction_aux_data (H : Matrix (Fin s) (Fin n) ℤ)
    (p : ℕ) (x : Pivot s n) : Value :=
  .pair (.pair (.integerMatrix H) (.rat p)) (.pair (OddPivot.indices x.1) (.rat (p ^ x.2 : ℕ)))

variable {Ω : Type} {E : Env Ω} {n s p : Ω → ℕ}
  {H : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ} {x : ∀ i, Pivot (s i) (n i)}

private theorem projectionsSectionsAndReduction_aux_det {I : ∀ i, Fin (s i) → Fin (n i)}
    (matrix : SP E (fun i ↦ .integerMatrix (H i))) (keys : SP E (fun i ↦ OddPivot.indices (I i))) :
    SP E (fun i ↦ .rat ((H i).submatrix id (I i)).det) := by
  have a : SP E (fun i ↦ .mat (overQ (H i))) := matrix
  refine (a.pickColumns (C := I) keys).determinant.congr fun i ↦ congrArg Value.rat ?_
  rw [Int.cast_det]
  rfl

private theorem projectionsSectionsAndReduction_aux_mod {I : ∀ i, Fin (s i) → Fin (n i)} {d : Ω → ℕ}
    (silent' : ∀ i, E.oracle i = silent)
    (matrix : SP E (fun i ↦ .integerMatrix (H i))) (keys : SP E (fun i ↦ OddPivot.indices (I i)))
    (power : SP E (fun i ↦ .rat (d i))) :
    ISP E (fun i ↦ .bit (decide (d i ∣ magnitude (H i) (I i)))) := by
  have den : SP E (fun i ↦ .rat (d i : ℤ)) := power.congr fun _ ↦ by simp
  refine (ISP.dividesZ silent' den (projectionsSectionsAndReduction_aux_det matrix keys)).congr fun i ↦ ?_
  simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, magnitude]
  congr 2

private theorem projectionsSectionsAndReduction_aux_check (silent' : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ projectionsSectionsAndReduction_aux_data (H i) (p i) (x i))) :
    ISP E (fun i ↦ .bit (decide (projectionsSectionsAndReduction_aux_test (H i) (p i) (x i)))) := by
  unfold projectionsSectionsAndReduction_aux_data at data
  have power : SP E (fun i ↦ .rat (p i ^ ((x i).2 + 1) : ℕ)) :=
    (data.snd.snd.mulQ data.fst.snd).congr fun i ↦ by simp [pow_succ]
  exact (projectionsSectionsAndReduction_aux_mod silent' data.fst.fst data.snd.fst power).congr fun i ↦ by
    simp [projectionsSectionsAndReduction_aux_test]
    congr 1

private theorem projectionsSectionsAndReduction_aux_masks (silent' : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ projectionsSectionsAndReduction_aux_data (H i) (p i) (x i))) :
    ISP E (fun i ↦ Value.vec (s i) fun j ↦ .mask (projectionsSectionsAndReduction_aux_options (H i) (p i) (x i) j)) := by
  unfold projectionsSectionsAndReduction_aux_data at data
  have power : SP E (fun i ↦ .rat (p i ^ ((x i).2 + 1) : ℕ)) :=
    (data.snd.snd.mulQ data.fst.snd).congr fun i ↦ by simp [pow_succ]
  have keys := data.snd.fst
  have mat := data.fst.fst
  refine (keys.len.integer silent').vec fun V l a ↦ ?_
  have row := (mat.pull l).get (i := fun j ↦ j.2) a
  refine (row.len.integer (l.silent silent')).vec fun W k b ↦ ?_
  let I := fun i : Steps (fun j : Steps s ↦ n j.1) ↦ update (x i.1.1).1 i.1.2 i.2
  have key : SP W (fun i ↦ OddPivot.indices (I i)) := by
    refine (keys.len.pull (k.trans l)).vec fun _ m j ↦ ?_
    have old := (keys.pull (m.trans (k.trans l))).get (i := fun i ↦ i.2) j
    refine ((((a.pull k).pull m).eqFin j).ite (b.pull m) old).congr fun i ↦ ?_
    simp only [I, update_apply, eq_comm]
    split <;> rfl
  have div := projectionsSectionsAndReduction_aux_mod (k.silent (l.silent silent')) (mat.pull (k.trans l)) key
    (power.pull (k.trans l))
  refine div.share (k.silent (l.silent silent')) fun _ t mask ↦ ?_
  exact (mask.neg.iff (B := fun i ↦ i.2 ∈ projectionsSectionsAndReduction_aux_options (H i.1.1) (p i.1.1) (x i.1.1)
    i.1.2) fun i ↦ by simp [projectionsSectionsAndReduction_aux_options, I]).integer (t.silent (k.silent (l.silent silent')))

private theorem projectionsSectionsAndReduction_aux_advance (silent' : ∀ i, E.oracle i = silent)
    (data : SP E (fun i ↦ projectionsSectionsAndReduction_aux_data (H i) (p i) (x i))) :
    ISP E (fun i ↦ start (projectionsSectionsAndReduction_aux_data (H i) (p i) (projectionsSectionsAndReduction_aux_next (H i) (p i) (x i)))) := by
  refine (projectionsSectionsAndReduction_aux_masks silent' data).share silent' fun F l masks ↦ ?_
  have active : SP F (fun i ↦ .mask (projectionsSectionsAndReduction_aux_rows (H i) (p i) (x i))) := by
    refine masks.len.mask fun _ a j ↦ ?_
    have mask := (masks.pull a).get (i := fun i ↦ i.2) j
    have hit := mask.len.any (R := fun (i : Steps s) t ↦
      t ∈ projectionsSectionsAndReduction_aux_options (H i.1) (p i.1) (x i.1) i.2) fun _ k t ↦ (mask.pull k).mem t
    exact hit.iff fun _ ↦ by rw [projectionsSectionsAndReduction_aux_rows, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]; rfl
  have first := StarCode.stepCode active.len.empty active
  unfold projectionsSectionsAndReduction_aux_data at data
  have d := data.pull l
  have keys := d.snd.fst
  have moved : SP F (fun i ↦ OddPivot.indices (projectionsSectionsAndReduction_aux_move (H i) (p i) (x i))) := by
    refine keys.len.vec fun _ k j ↦ ?_
    have old := (keys.pull k).get (i := fun i ↦ i.2) j
    have mask := (masks.pull k).get (i := fun i ↦ i.2) j
    refine (((first.pull k).mem j).ite (ForestCode.preferCode old mask) old).congr fun _ ↦ ?_
    unfold projectionsSectionsAndReduction_aux_move
    split <;> rfl
  have hit := active.len.any (R := fun i t ↦ t ∈ projectionsSectionsAndReduction_aux_rows (H i) (p i) (x i))
    fun _ k t ↦ (active.pull k).mem t
  have power : SP F (fun i ↦ .rat (p i ^ (projectionsSectionsAndReduction_aux_next (H i) (p i) (x i)).2 : ℕ)) := by
    refine (hit.iteQ (Run.oneQ F) (d.snd.snd.mulQ d.fst.snd)).congr fun i ↦ ?_
    by_cases h : ∃ j, j ∈ projectionsSectionsAndReduction_aux_rows (H i) (p i) (x i) <;>
      simp [projectionsSectionsAndReduction_aux_next, Finset.Nonempty, h, pow_succ]
  exact (((Run.one F).both (Run.oneQ F)).both (d.fst.both (moved.both power))).integer
    (l.silent silent')

private abbrev projectionsSectionsAndReduction_aux_code (N : Ω → ℕ) :=
  ProgramBounds.Runs N N

local notation "BitCode" => projectionsSectionsAndReduction_aux_code

variable {N : Ω → ℕ} {a b c : Ω → Value}

private theorem projectionsSectionsAndReduction_aux_compile
    (w : Seed.Integral.Fits N (fun _ _ ↦ True) a)
    (run : ∀ F : Env Ω, (∀ i, F.oracle i = silent) → SP F a → ISP F b) :
    BitCode N (fun i ↦ start (a i)) b := by
  let F : Env Ω := ⟨fun _ ↦ silent,N,a,fun _ _ ↦ True,w.1,w.2⟩
  obtain ⟨q,t,h,ht,hb⟩ := Seed.Integral.simulated (run F (fun _ ↦ rfl) (Run.arg F))
  exact ⟨.code q,t,fun i ↦ .code (h i),fun i ↦ (Seed.Integral.noCalls (h i)).1,ht,hb⟩

private theorem projectionsSectionsAndReduction_aux_initial (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (input : SP E (fun i ↦ .pair (.integerMatrix (H i)ᵀ) (.rat (p i)))) :
    SP E (fun i ↦ projectionsSectionsAndReduction_aux_data (H i) (p i) (Normal.cols (full i),0)) := by
  have trans : SP E (fun i ↦ .mat (overQ (H i))ᵀ) := input.fst
  have keys : SP E (fun i ↦ OddPivot.indices (Normal.cols (full i))) :=
    trans.greedyOrder trans.len.empty (fun i ↦ Normal.rank (full i))
  have matrix : SP E (fun i ↦ .integerMatrix (H i)) := trans.transposed keys.len
  exact (matrix.both input.snd).both (keys.both ((Run.oneQ E).congr fun i ↦ by simp))

private theorem projectionsSectionsAndReduction_aux_size (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (input : Seed.Integral.Fits N (fun _ _ ↦ True)
      (fun i ↦ .pair (.integerMatrix (H i)ᵀ) (.rat (p i)))) :
    Seed.Integral.Fits N (fun _ _ ↦ True) (fun i ↦ .pair (.integerMatrix (H i)) (.rat (p i))) ∧
    Time N (fun i ↦ (magnitude (H i) (Normal.cols (full i))).size) := by
  let E : Env Ω := ⟨fun _ ↦ silent,N,fun i ↦ .pair (.integerMatrix (H i)ᵀ) (.rat (p i)),
    fun _ _ ↦ True,input.1,input.2⟩
  have h := projectionsSectionsAndReduction_aux_initial (p := p) full (E := E) (Run.arg E)
  unfold projectionsSectionsAndReduction_aux_data at h
  have src := h.fst.integer (fun _ ↦ rfl)
  have det := (projectionsSectionsAndReduction_aux_det h.fst.fst h.snd.fst).integer (fun _ ↦ rfl)
  refine ⟨⟨src.words,src.width⟩,det.width.mono fun i ↦ ?_⟩
  simp only [Value.width, RationalTape.ratSize, Rat.num_intCast, magnitude]
  omega

private theorem projectionsSectionsAndReduction_aux_fits {d : Ω → ℕ}
    (hs : Time N s) (hn : Time N n)
    (baseData : Seed.Integral.Fits N (fun _ _ ↦ True)
      (fun i ↦ .pair (.integerMatrix (H i)) (.rat (p i))))
    (hd : Time N (fun i ↦ (d i).size)) (bound : ∀ i, p i ^ (x i).2 ≤ d i) :
    Seed.Integral.Fits N (fun _ _ ↦ True) (fun i ↦ projectionsSectionsAndReduction_aux_data (H i) (p i) (x i)) := by
  refine ⟨WordCost.pair baseData.1 (WordCost.pair
    (WordCost.vec hs (WordCost.index (hn.pull Sigma.fst))) (.const 1)),baseData.2.max ?_⟩
  refine (hd.add (.const 2)).mono ?_
  · intro i
    have le := Nat.size_le_size (bound i)
    simp only [Value.width, OddPivot.indices, RationalTape.ratSize, Rat.num_natCast,
      Rat.den_natCast, Int.natAbs_natCast, Nat.size_one]
    exact max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _) (by omega)

private theorem projectionsSectionsAndReduction_aux_loop {m : Ω → ℕ} {f : ∀ i, ℕ → Pivot (s i) (n i)}
    (hm : Time N m)
    (fit : Seed.Integral.Fits (fun i : Steps (fun j ↦ m j + 1) ↦ N i.1) (fun _ _ ↦ True)
      (fun i ↦ projectionsSectionsAndReduction_aux_data (H i.1) (p i.1) (f i.1 i.2.val)))
    (test : ∀ i j, j ≤ m i → (projectionsSectionsAndReduction_aux_test (H i) (p i) (f i j) ↔ j < m i))
    (step : ∀ i j, f i (j+1) = projectionsSectionsAndReduction_aux_next (H i) (p i) (f i j)) :
    BitCode N (fun i ↦ start (projectionsSectionsAndReduction_aux_data (H i) (p i) (f i 0)))
      (fun i ↦ start (projectionsSectionsAndReduction_aux_data (H i) (p i) (f i (m i)))) := by
  refine ProgramBounds.Runs.loop (W := N) (f := fun i j ↦ start (projectionsSectionsAndReduction_aux_data (H i) (p i) (f i j))) hm
    (projectionsSectionsAndReduction_aux_compile fit ?_) (projectionsSectionsAndReduction_aux_compile fit ?_)
  · intro F h data
    refine (projectionsSectionsAndReduction_aux_check h data).congr fun i ↦ ?_
    simp only [test i.1 i.2.val (Nat.le_of_lt_succ i.2.isLt)]
  · intro F h data
    exact (projectionsSectionsAndReduction_aux_advance h data).congr fun i ↦ by rw [step]

private theorem projectionsSectionsAndReduction_aux_limit {k : ℕ} (H : Matrix (Fin r) (Fin k) ℤ) (I : Fin r → Fin k)
    (p : ℕ) (hp : p.Prime) (h : magnitude H I ≠ 0) :
    projectionsSectionsAndReduction_aux_fuel H p (I,0) ≤ ((magnitude H I).size + 1)^2 := by
  have le : (magnitude H I).factorization p < (magnitude H I).size := by
    apply Nat.lt_size.mpr
    exact (Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.ordProj_dvd _ _))
  exact (Nat.sub_le ..).trans (Nat.pow_le_pow_left (Nat.succ_le_succ le.le) _)

private theorem projectionsSectionsAndReduction_aux_search (hs : Time N s) (hn : Time N n)
    (hp : ∀ i, (p i).Prime) (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (input : Seed.Integral.Fits N (fun _ _ ↦ True)
      (fun i ↦ .pair (.integerMatrix (H i)ᵀ) (.rat (p i)))) :
    ∃ I : ∀ i, Fin (s i) → Fin (n i),
      BitCode N (fun i ↦ start (.pair (.integerMatrix (H i)ᵀ) (.rat (p i))))
        (fun i ↦ OddPivot.indices (I i)) ∧
      ∀ i (L : RationalSpace (Fin (n i))), IntegralBasis (H i)ᵀ L →
        ∃ f : Fin (s i) ↪ Fin (n i), PrimeChart (p i) L f ∧ I i = f := by
  let x := fun i ↦ (Normal.cols (full i),0)
  have good (i) : projectionsSectionsAndReduction_aux_good (H i) (p i) (x i) :=
    ⟨Int.natAbs_ne_zero.mpr (Normal.nonsingular (full i)), by simp [x], by simp [x]⟩
  choose m f startAt limit spec step using fun i ↦ projectionsSectionsAndReduction_aux_trace _ _ (hp i) _ (good i)
  obtain ⟨baseData,bound⟩ := projectionsSectionsAndReduction_aux_size full input
  have hm : Time N m := ((bound.add (.const 1)).pow 2).mono fun i ↦
    (limit i).trans (projectionsSectionsAndReduction_aux_limit _ _ _ (hp i) (good i).1)
  let data := fun i j ↦ projectionsSectionsAndReduction_aux_data (H i) (p i) (f i j)
  have init : BitCode N (fun i ↦ start (.pair (.integerMatrix (H i)ᵀ) (.rat (p i))))
      (fun i ↦ start (data i 0)) := by
    refine projectionsSectionsAndReduction_aux_compile input fun E silent' src ↦ ?_
    have h := projectionsSectionsAndReduction_aux_initial full src
    refine (((Run.one E).both (Run.oneQ E)).both h).integer silent' |>.congr fun i ↦ ?_
    unfold data
    rw [startAt]
    rfl
  let J := Steps (fun i ↦ m i + 1)
  have fit : Seed.Integral.Fits (fun i : J ↦ N i.1) (fun _ _ ↦ True)
      (fun i ↦ data i.1 i.2.val) := by
    exact projectionsSectionsAndReduction_aux_fits (x := fun i : J ↦ f i.1 i.2.val) (H := fun i ↦ H i.1) (p := fun i ↦ p i.1)
      (hs.pull Sigma.fst) (hn.pull Sigma.fst) ⟨baseData.1.pull Sigma.fst,baseData.2.pull Sigma.fst⟩
      (bound.pull Sigma.fst) fun i ↦ (spec i.1 i.2.val (Nat.le_of_lt_succ i.2.isLt)).2.1
  have loop := projectionsSectionsAndReduction_aux_loop (H := H) (p := p) (f := f) hm fit
    (fun i j h ↦ (spec i j h).2.2) step
  let last := fun i ↦ (⟨i,Fin.last (m i)⟩ : J)
  refine ⟨fun i ↦ (f i (m i)).1, ProgramBounds.Runs.comp (ProgramBounds.Runs.comp init loop) ?_, ?_⟩
  · have size : Seed.Integral.Fits N (fun _ _ ↦ True) (fun i ↦ data i (m i)) :=
      ⟨fit.1.pull last,fit.2.pull last⟩
    refine projectionsSectionsAndReduction_aux_compile size fun F silent' src ↦ ?_
    unfold data projectionsSectionsAndReduction_aux_data at src
    exact src.snd.fst.integer silent'
  · intro i L basis
    have h := spec i (m i) le_rfl
    exact projectionsSectionsAndReduction_aux_done _ _ _ L (hp i) basis h.1 (fun t ↦ lt_irrefl _ (h.2.2.mp t))

private structure projectionsSectionsAndReduction_aux_task where
  n : ℕ
  s : ℕ
  L : RationalSpace (Fin n)
  Φ : Matrix (Fin n) (Fin s) ℤ
  p : ℕ
  basis : IntegralBasis Φ L
  prime : p.Prime

private theorem projectionsSectionsAndReduction_aux_program :
    ∃ (q : Program) (d e : ℕ), ∀ {n s : ℕ} (L : RationalSpace (Fin n))
      (Φ : Matrix (Fin n) (Fin s) ℤ) (p : ℕ), IntegralBasis Φ L → p.Prime →
      BitRun q d e (n + s) (.pair (.integerMatrix Φ) (.rat p)) fun out ↦
        ∃ I : Fin s ↪ Fin n, PrimeChart p L I ∧ out = .vec s fun i ↦ .idx (I i).val := by
  let Ω := projectionsSectionsAndReduction_aux_task
  let a := fun i : Ω ↦ Value.pair (.integerMatrix i.Φ) (.rat i.p)
  let N := fun i : Ω ↦ i.n + i.s + (start (a i)).width
  have hn : Time N (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold N; omega
  have hs : Time N (fun i ↦ i.s) := Small.base.mono fun i ↦ by unfold N; omega
  have h : Seed.Integral.Fits N (fun _ _ ↦ True) a := by
    refine ⟨WordCost.pair (WordCost.vec hn (WordCost.vec (hs.pull Sigma.fst) (.const 1)))
      (.const 1),Small.base.mono fun i ↦ ?_⟩
    exact le_trans (le_max_right _ _) (Nat.le_add_left ..)
  obtain ⟨I,⟨q,t,exec,calls,ht,hb⟩,ok⟩ := projectionsSectionsAndReduction_aux_search
    (H := fun i : Ω ↦ i.Φᵀ) hs hn (fun i ↦ i.prime) (fun i ↦ i.basis.1) h
  obtain ⟨d,hd⟩ := ht.bound
  obtain ⟨e,he⟩ := hb.bound
  refine ⟨q,d,e,?_⟩
  intro n s L Φ p basis prime
  let i : Ω := ⟨n,s,L,Φ,p,basis,prime⟩
  obtain ⟨f,good,hf⟩ := ok i L basis
  exact ⟨t i,_,exec i,calls i,hd i,he i,f,good,congrArg OddPivot.indices hf⟩

end

/-- Lemma 2.5 (Projections, sections and reduction modulo a prime). The projected
lattice index enters the product bound. Reduction preserves dimension and any chart
with denominators prime to p reduces to a basis. A single bit-polynomial algorithm
finds a suitable basis set, with p supplied as an integer register. The rank loss
controls divisibility of the index and equals both codimensions. Positivity of
the index rules out the infinite-index convention. -/
theorem projectionsSectionsAndReduction :
    (∀ {E : Type} [Fintype E] (L : RationalSpace E) (X : Set E),
      0 < projectionIndex L X ∧ projectionIndex L X * μ (proj L X) * μ (sect L Xᶜ) ≤ μ L ∧
      (∀ {E' : Type} [Fintype E'] (L' : RationalSpace E'), CoordinateMinor L L' → μ L' ≤ μ L) ∧
      ∀ (p : ℕ) [Fact p.Prime],
        finrank (ZMod p) (reduction p L) = finrank ℚ L ∧
        (∃ I : Fin (finrank ℚ L) ↪ E, PrimeChart p L I) ∧
        (∀ {s : ℕ} (I : Fin s ↪ E) (Φ : Matrix E (Fin s) ℚ),
          Chart L I Φ → PrimeToDenominators p Φ →
          let A := Φ.map (reduceRat p)
          LinearIndependent (ZMod p) A.col ∧
            Submodule.span (ZMod p) (Set.range A.col) = reduction p L) ∧
        let ρ := finrank ℚ (proj L X)
        let ρp := finrank (ZMod p) (proj (reduction p L) X)
        let loss := ρ - ρp
        p ^ loss ∣ projectionIndex L X ∧ ρp ≤ ρ ∧ loss ≤ Nat.log p (μ L) ∧
        proj (reduction p L) X ≤ reduction p (proj L X) ∧
        finrank (ZMod p) (reduction p (proj L X)) - ρp = loss ∧
        reduction p (sect L Xᶜ) ≤ sect (reduction p L) Xᶜ ∧
        finrank (ZMod p) (sect (reduction p L) Xᶜ) -
          finrank (ZMod p) (reduction p (sect L Xᶜ)) = loss) ∧
    ∃ (q : Program) (d e : ℕ), ∀ {n s : ℕ} (L : RationalSpace (Fin n))
      (Φ : Matrix (Fin n) (Fin s) ℤ) (p : ℕ), IntegralBasis Φ L → p.Prime →
      BitRun q d e (n + s) (.pair (.integerMatrix Φ) (.rat p)) fun out ↦
        ∃ I : Fin s ↪ Fin n, PrimeChart p L I ∧ out = .vec s fun i ↦ .idx (I i).val := by
  constructor
  · intro E _ L X
    have h : 0 < projectionIndex L X ∧ projectionIndex L X * μ (proj L X) * μ (sect L Xᶜ) ≤ μ L := by
      exact projectionsSectionsAndReduction_aux_transport L X _
        ((fun S : Set E ↦ (inferInstance : Fintype ↥(Sᶜ))) Xᶜ)
        ((fun S : Set E ↦ (inferInstance : Fintype S)) Xᶜ) (compl_compl X)
        (projectionsSectionsAndReduction_aux_product L Xᶜ)
    refine ⟨h.1, h.2, fun L' ↦ projectionsSectionsAndReduction_aux_minor L L', ?_⟩
    intro p hp
    have dim := projectionsSectionsAndReduction_aux_dim p L
    refine ⟨dim, projectionsSectionsAndReduction_aux_exists p L,
      fun I Φ c ok ↦ projectionsSectionsAndReduction_aux_chart L I Φ c ok, ?_⟩
    intro ρ ρp loss
    have dv := projectionsSectionsAndReduction_aux_dvd p L X
    have sub := projectionsSectionsAndReduction_aux_proj p L X
    have rank := Submodule.finrank_mono sub
    have eq := projectionsSectionsAndReduction_aux_dim p (proj L X)
    have le : ρp ≤ ρ := rank.trans_eq eq
    refine ⟨dv, le, ?_, sub, by rw [eq],
      projectionsSectionsAndReduction_aux_sect p L Xᶜ, ?_⟩
    · have small : projectionIndex L X ≤ μ L :=
        ((Nat.le_mul_of_pos_right _ (show 0 < μ (proj L X) from Cap.rho_pos _)).trans
          (Nat.le_mul_of_pos_right _ (show 0 < μ (sect L Xᶜ) from Cap.rho_pos _))).trans h.2
      exact Nat.le_log_of_pow_le hp.out.one_lt ((Nat.le_of_dvd h.1 dv).trans small)
    · rw [projectionsSectionsAndReduction_aux_dim p (sect L Xᶜ)]
      have := projectionsSectionsAndReduction_aux_sum L X
      have := projectionsSectionsAndReduction_aux_sum (reduction p L) X
      unfold loss ρ ρp
      omega
  · exact projectionsSectionsAndReduction_aux_program

end GroupOptimization.DeltaModularIP
end
