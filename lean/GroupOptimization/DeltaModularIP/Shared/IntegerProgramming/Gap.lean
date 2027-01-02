import GroupOptimization.DeltaModularIP.Shared.Pricing.Size
import GroupOptimization.DeltaModularIP.Shared.Prune.Axis
import GroupOptimization.DeltaModularIP.Shared.Trace.Cost
import GroupOptimization.DeltaModularIP.Shared.Triangular.Lipschitz

/-! # Primitive presentations over arbitrary finite coordinate types

The factorization of the integer row lattice splits off the common
divisor of the maximal minors. Its primitive factor has the original
rational column space and an integral left inverse.
-/

namespace GroupOptimization.DeltaModularIP.Shared

open Matrix Module Cap Replication

variable {ι : Type} {m n D : ℕ}

theorem Cap.Presents.rank_transpose {A : Matrix (Fin n) ι ℤ} {L : Submodule ℚ (ι → ℚ)}
    (hA : Presents A L) : (overQ Aᵀ).rank = n := by
  rw [overQ,transpose_map,rank_eq_finrank_span_cols,col_transpose,
    finrank_span_eq_card hA.1,Fintype.card_fin]

theorem Lattice.Factorization.presents_primitive {C : Matrix (Fin m) (Fin n) ℤ}
    (F : Lattice.Factorization C) (hr : (overQ C).rank = n) :
    Presents F.Tᵀ (rowSpace Cᵀ) := by
  have ht : Presents F.Tᵀ (rowSpace F.Tᵀ) :=
    ⟨Lattice.independent_of_leftInv F.leftInv ℚ,rfl⟩
  have hle : rowSpace Cᵀ ≤ rowSpace F.Tᵀ := by
    rw [rowSpace_eq_range,rowSpace_eq_range,transpose_map,transpose_map,
      transpose_transpose,transpose_transpose]
    rintro _ ⟨x,rfl⟩
    refine ⟨overQ F.J *ᵥ x,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,overQ,← Matrix.map_mul,← F.product]
  exact ⟨ht.1,(Submodule.eq_of_le_of_finrank_le hle
    (ht.dim.trans (presents_transpose C hr).dim.symm).le).symm⟩

namespace Cap

variable [Fintype ι]

/-- Choose an integer presentation with content one and exactly the rank
many rows. The same construction covers rank zero and the empty label set. -/
theorem exists_primitive_presentation (L : Submodule ℚ (ι → ℚ)) :
    ∃ A : Matrix (Fin (finrank ℚ L)) ι ℤ, Presents A L ∧ content A = 1 := by
  obtain ⟨A,hA⟩ := exists_presentation L
  let e := Fintype.equivFin ι
  have hp := presents e.symm.surjective hA
  obtain ⟨F⟩ := Lattice.exists_factorization _ hp.rank_transpose
  have ht := F.presents_primitive hp.rank_transpose
  rw [transpose_transpose,hp.2] at ht
  have h := presents e.surjective ht
  have hi : Function.RightInverse e e.symm := e.symm_apply_apply
  rw [copies_leftInverse L hi] at h
  exact ⟨_,h,(content_copies _ e.surjective).trans F.primitive⟩

/-- The original cap bounds the unnormalized maximal minors of a primitive
presentation. -/
theorem AtMost.exists_primitive {L : Submodule ℚ (ι → ℚ)} (h : AtMost L D) :
    ∃ A : Matrix (Fin (finrank ℚ L)) ι ℤ, Presents A L ∧ content A = 1 ∧
      ∀ I, magnitude A I ≤ D := by
  obtain ⟨A,hA,hc⟩ := exists_primitive_presentation L
  exact ⟨A,hA,hc,by simpa [normalized,hc] using hA.atMost_iff.mp h⟩

end Cap

end GroupOptimization.DeltaModularIP.Shared

/-!
# A comparison supplied on the original rows

This variant of the reduction asks for an explicit TU
matrix on the row labels. The comparison is over the rationals. The
program has to respect the original dimension-only time bound.
-/


/-! # A rational comparison bounds the saturated binary distance -/


/-! # Composing the guide finder and the guided solver

Both calls use the original dimension sum as the time parameter.
The width of the computed matrix is covered by the first call's
register bound when the second call reads it alongside the input.
-/


/-!
# Binary packing bounds

Combine strict descent on direct sums, monotonicity for binary minors and
the valuation bound for the original rational space. There is no need to
commute reduction with the minor operations.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Replication Saturation Triangular

variable {ι κ η : Type} [Fintype ι] {s D : ℕ} {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {L : Submodule ℚ (ι → ℚ)} {V : Submodule (ZMod 2) (κ → ZMod 2)}

theorem NonregularSum.le_sigma (h : NonregularSum U s) : s ≤ sigma U := by
  rename_i g
  revert g
  induction h with
  | zero => intro; exact Nat.zero_le _
  | one hn =>
    intro
    exact Nat.pos_of_ne_zero (fun hz => hn (sigma_eq_zero_iff.mp hz))
  | @cons ι κ U V s hn _ ih =>
    intro g
    let := Fintype.ofInjective (Sum.inl : ι → ι ⊕ κ) Sum.inl_injective
    let := Fintype.ofInjective (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective
    have h := Nat.succ_le_of_lt (lt_of_le_of_lt ih (sigma_lt_directSum hn V))
    convert h using 2

/-- Allow any sequence of coordinate minors and any bijection of the
remaining labels with the labels of the direct sum. -/
theorem packingBound :
    ∀ {ι κ η : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (V : Submodule (ZMod 2) (κ → ZMod 2)) (e : η ≃ κ) (s : ℕ),
      Minor U V → NonregularSum (copies V e) s → s ≤ sigma U ∧ sigma U ≤ tau U := by
  intro ι κ η _ U V e s hm hs
  have := hm.finite
  let := Fintype.ofFinite κ
  let := Fintype.ofEquiv κ e.symm
  exact ⟨hs.le_sigma.trans ((sigma_copies_le V e).trans (sigma_minor_le hm)), sigma_le_tau U⟩

end GroupOptimization.DeltaModularIP.Shared

/-!
# A raw determinant witness for physical binary minors

The input rows of the transposed presentation can be dependent over
the binary field. Transfer a list from a binary basis back along the
identity restriction. The adapted determinant argument only requires
rational independence of the presentation rows.
-/

set_option autoImplicit false


/-! # Lifting binary rows through a change of exterior -/

namespace GroupOptimization.DeltaModularIP.Shared

open Matrix Saturation

variable {X Y : Type}

theorem OddLift.mem {v : X → ℚ} {u : X → ZMod 2} (h : OddLift v u)
    {L : Submodule ℚ (X → ℚ)} (hv : v ∈ L) : u ∈ modTwo L := by
  obtain ⟨d,_,z,hz,he⟩ := h
  exact mem_modTwo.mpr ⟨z,(funext hz).symm ▸ L.smul_mem (d : ℚ) hv,funext he⟩

theorem OddLift.read {v : X → ℚ} {u : X → ZMod 2} (h : OddLift v u) (f : Y → X) :
    OddLift (v ∘ f) (u ∘ f) := by
  obtain ⟨d,hd,z,hz,he⟩ := h
  exact ⟨d,hd,z ∘ f,fun i ↦ hz (f i),fun i ↦ he (f i)⟩

/-- A common odd multiplier keeps both binary words unchanged. -/
theorem OddLift.concat {v : X → ℚ} {u : X → ZMod 2} {w : Y → ℚ} {b : Y → ZMod 2}
    (hx : OddLift v u) (hy : OddLift w b) : OddLift (Sum.elim v w) (Sum.elim u b) := by
  obtain ⟨d,hd,z,hz,he⟩ := hx
  obtain ⟨e,he',a,ha,hb⟩ := hy
  refine ⟨d*e,by simp [hd,he'],Sum.elim (fun i ↦ e * z i) (fun j ↦ d * a j),?_,?_⟩
  · rintro (i|j)
    · simp [hz]
      ring
    · simp [ha,mul_assoc]
  · rintro (i|j) <;> simp [he',hd,he,hb]

namespace Panel

open Binary Trace Display Module

variable {t : ℕ} (P : Panel X t) (Q : Panel Y t)

theorem private_left {x} (hx : x ∈ space P.A) :
    Sum.elim x (0 : Y → ℚ) ∈ P.join Q := by
  let f := (joinWords ℚ X Y).comp (LinearMap.inl ℚ (X → ℚ) (Y → ℚ))
  suffices space P.A ≤ (P.join Q).comap f from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨Sum.inl i,by funext j; cases j <;> rfl⟩

theorem private_right {y} (hy : y ∈ space Q.A) :
    Sum.elim (0 : X → ℚ) y ∈ P.join Q := by
  let f := (joinWords ℚ X Y).comp (LinearMap.inr ℚ (X → ℚ) (Y → ℚ))
  suffices space Q.A ≤ (P.join Q).comap f from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨Sum.inr (Sum.inr i),by funext j; cases j <;> rfl⟩

theorem shared_row (i : Fin t) : Sum.elim (P.B.row i) (Q.B.row i) ∈ P.join Q :=
  Submodule.subset_span ⟨Sum.inr (Sum.inl i),by funext j; cases j <;> rfl⟩

theorem glue_le_modTwo : Trace.glue P.side Q.side ≤ modTwo (P.join Q) := by
  apply glue_le_of_generators
  · intro x hx
    rw [P.section_eq] at hx
    obtain ⟨z,hz,rfl⟩ := mem_modTwo.mp hx
    refine mem_modTwo.mpr ⟨Sum.elim z 0,?_,by funext j; cases j <;> simp⟩
    convert P.private_left Q hz using 1
    funext j
    cases j <;> simp
  · intro y hy
    rw [Q.section_eq] at hy
    obtain ⟨z,hz,rfl⟩ := mem_modTwo.mp hy
    refine mem_modTwo.mpr ⟨Sum.elim 0 z,?_,by funext j; cases j <;> simp⟩
    convert P.private_right Q hz using 1
    funext j
    cases j <;> simp
  · intro i
    obtain ⟨x,hx,ht,hv⟩ := P.shared i
    obtain ⟨y,hy,hs,hw⟩ := Q.shared i
    exact ⟨_,(hv.concat hw).mem (P.shared_row Q i),
      mem_glue_elim.mpr ⟨hx,hy,ht.trans hs.symm⟩,ht⟩

end Panel

end GroupOptimization.DeltaModularIP.Shared

/-! # The flag bound, its cap estimate, and the sufficient binary hypothesis -/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Saturation GroupOptimization.DeltaModularIP.Shared.Flag Triangular

/-- First discard the regular layers, then use triangular descent. -/
theorem flagBound :
    open Cap Module in
    ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)),
      Flag.nonregularity U ≤ 2 ^ (Triangular.tau U + 1) - 2 :=
  fun U ↦ bound_of_chains U (nonregular_chain_le U) _ (nonregularity_mem U)

/-- The arithmetic estimate, including the rounding. -/
theorem cappedFlags :
    ∀ {ι : Type} [Fintype ι] (D : ℕ) (L : Submodule ℚ (ι → ℚ)), Cap.AtMost L D →
      nonregularity (modTwo L) ≤ 2 ^ (Nat.log 2 D + 1) - 2 ∧
        2 ^ (Nat.log 2 D + 1) - 2 ≤ 2 * D - 2 := by
  intro ι _ D L hL
  constructor
  · exact (flagBound _).trans (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (tau_modTwo_le_log hL))) _)
  rw [pow_succ,mul_comm]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hL.pos.ne')) _

end GroupOptimization.DeltaModularIP.Shared

/-! # Rank bounds for arbitrary minors and active gaps

The section extended by zero lies inside the original binary space.
Its codimension is the rank of the contracted labels. Dualizing gives
the cost of deletion. We delete first to use the existing grade indexing.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Replication Triangular Function Module

variable {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))

namespace Binary

theorem regularDistance_le_sectionSpace_add_rank (S : Set ι) :
    regularDistance U ≤ regularDistance (sectionSpace U S) +
      finrank (ZMod 2) (project U Sᶜ) := by
  have h : cutSum S (sectionSpace U S) ⊥ ≤ U := by
    intro x hx
    obtain ⟨hs, hz⟩ := mem_cutSum.mp hx
    exact cutSum_sectionSpace_le U S
      (mem_cutSum.mpr ⟨hs, (bot_le : ⊥ ≤ sectionSpace U Sᶜ) hz⟩)
  have hd := regularDistance_triangle U (cutSum S (sectionSpace U S) ⊥)
  rw [distance_comm, distance_of_le h, finrank_cutSum, finrank_bot] at hd
  have hb := regularDistance_cutSum_le S (sectionSpace U S) ⊥
  rw [regular_bot.zero] at hb
  have := finrank_sectionSpace_add_finrank_project U S
  omega

theorem regularDistance_le_project_add_rank (S : Set ι) :
    regularDistance U ≤ regularDistance (project U S) +
      finrank (ZMod 2) (project (dual U) Sᶜ) := by
  classical
  simpa only [← dual_project, regularDistance_dual] using
    regularDistance_le_sectionSpace_add_rank (dual U) S

end Binary

end GroupOptimization.DeltaModularIP.Shared

/-! # Appending an active pair to a list lifted from a projection -/

namespace GroupOptimization.DeltaModularIP.Shared

open Matrix Binary Function Relations Triangular
open scoped Classical

theorem Triangular.Active.append {E : Type} [Fintype E] {r k : ℕ} {A : Matrix (Fin r) E ℤ}
    {x : Bits E} {t : Bits (Fin r)} (active : Active A x t)
    {X : Fin k → Bits E} {T : Fin k → Bits (Fin r)} (list : IsList A X T)
    (dis : ∀ i, Apart (X i) (cocycle A t)) (zero : ∀ i, pairing A (X i) t = 0) :
    IsList A (Fin.snoc X x) (Fin.snoc T t) := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using active.cycle
    | cast i => simpa only [Fin.snoc_castSucc] using list.cycle i
  · intro i j le
    cases i using Fin.lastCases with
    | last =>
      rw [le_antisymm (Fin.le_last j) le,Fin.snoc_last,Fin.snoc_last]
      exact active.apart
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using dis i
      | cast j => simpa only [Fin.snoc_castSucc] using list.apart i j le
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using active.nonzero
    | cast i => simpa only [Fin.snoc_castSucc] using list.diagonal i
  · intro i j lt
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) lt).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using zero i
      | cast j => simpa only [Fin.snoc_castSucc] using list.upper i j lt

theorem Prune.shorten :
    open Finset Module Cap Saturation in
    ∀ {E : Type} [Fintype E] {r : ℕ} (U : Space E) (A : Matrix (Fin r) E ℤ),
      Lifts A U → ∀ x t, x ∈ dual U → Apart x (cocycle A t) → pairing A x t ≠ 0 →
      ∀ S : Set E, Set.EqOn (cocycle A t) 0 S →
      (∀ y ∈ dual U, support y ⊆ S → pairing A y t = 0) →
      tau (project U S) < maxLength A := by
  intro E _ r U A lift x t hx apart nz S off kill
  have active : Active A x t := ⟨by rwa [lift.2],apart,nz⟩
  have h : Restriction A ∅ (Subtype.val : S → E) (project U S) := lift.restriction_copies _
  obtain ⟨k,X,T,bound,list,supp,_⟩ := h.lift_list h.vanishing_zero
  have inside (i) : support (X i) ⊆ S := by
    intro e he
    by_contra out
    apply he (supp i e (Set.notMem_empty _) ?_)
    rintro ⟨j,rfl⟩
    exact out j.property
  have dis (i) : Apart (X i) (cocycle A t) := fun _ he ↦ off (inside i he)
  have zero (i) : pairing A (X i) t = 0 :=
    kill _ (by rw [← lift.2]; exact list.cycle i) (inside i)
  exact lt_of_le_of_lt bound (active.append list dis zero).le_maxLength

end GroupOptimization.DeltaModularIP.Shared

/-! # Linear width under relabelling and iterated coordinate minors -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Replication

variable {K ι κ : Type} [Field K] [u : Fintype ι] [v : Fintype κ]

private theorem width_le_equiv (e : κ ≃ ι) (U : Submodule K (ι → K)) :
    linearWidth (copies U e) ≤ linearWidth U :=
  linearWidth_le_of_cuts e e.injective (fun S ↦ (cutOrder_equiv e U S).le)

theorem Binary.linearWidth_equiv (e : κ ≃ ι) (U : Submodule K (ι → K)) :
    linearWidth (copies U e) = linearWidth U := by
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  refine le_antisymm (width_le_equiv e U) ?_
  simpa only [copies_leftInverse _ hr] using width_le_equiv e.symm (copies U e)

theorem Minor.linearWidth_le {U : Submodule K (ι → K)} {V : Submodule K (κ → K)}
    (h : Minor U V) : linearWidth V ≤ linearWidth U := by
  revert v
  induction h with
  | refl =>
    intro v
    obtain rfl := Subsingleton.elim v u
    exact le_rfl
  | @project κ V h S ih =>
    intro v
    have := h.finite
    let := Fintype.ofFinite κ
    exact (linearWidth_project_le V S).trans ih
  | @sectionSpace κ V h S ih =>
    intro v
    have := h.finite
    let := Fintype.ofFinite κ
    exact (linearWidth_section_le V S).trans ih

theorem Binary.linearWidthProperties :
    ∀ {K ι : Type} [Field K] [Fintype ι] (U : Submodule K (ι → K)),
      LinearAtMost U (linearWidth U) ∧ linearWidth U ≤ Nat.card ι ∧
      linearWidth (dual U) = linearWidth U ∧
      (∀ {κ : Type} [Fintype κ] (e : κ ≃ ι), linearWidth (copies U e) = linearWidth U) ∧
      (∀ (S X : Set ι) [Fintype S],
        cutOrder (project U S) (Subtype.val ⁻¹' X) ≤ cutOrder U X ∧
        cutOrder (sectionSpace U S) (Subtype.val ⁻¹' X) ≤ cutOrder U X) ∧
      (∀ {κ : Type} [Fintype κ] (V : Submodule K (κ → K)), Minor U V →
        linearWidth V ≤ linearWidth U) ∧
      ∀ k : ℕ, k ≤ Nat.card ι → ∃ S : Set ι, Nat.card S = k ∧ cutOrder U S ≤ linearWidth U :=
  fun U ↦ ⟨linearAtMost_linearWidth U,linearWidth_le_card U,linearWidth_dual U,
    fun e ↦ linearWidth_equiv e U,
    fun S X ↦ ⟨cutOrder_project_le U S X,cutOrder_section_le U S X⟩,
    fun _ h ↦ h.linearWidth_le,linearWidth_bisect U⟩

end GroupOptimization.DeltaModularIP.Shared

/-! # Independent endpoints for the structural lemmas -/

namespace GroupOptimization.DeltaModularIP.Shared

open Binary Saturation Cap

/-- Rational duality preserves every normalized magnitude. Reduction by
saturation preserves dimension and commutes with orthogonal complementation. -/
theorem duality :
    open Module in
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
      spectrum (dual L) = spectrum L ∧ finrank (ZMod 2) (modTwo L) = finrank ℚ L ∧
        modTwo (dual L) = dual (modTwo L) :=
  fun L ↦ ⟨spectrum_dual L,finrank_modTwo L,modTwo_dual L⟩

/-- Project on the complement of S and section on S. In addition to the
parity conclusion, the multiplier is divisible by two
to the full projected rank loss. -/
theorem cutDescent :
    open Module in
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (S : Set ι)
      [Fintype S] [Fintype ↥(Sᶜ : Set ι)],
      let t := finrank ℚ (project L Sᶜ) - finrank (ZMod 2) (project (modTwo L) Sᶜ)
      project (modTwo L) Sᶜ ≤ modTwo (project L Sᶜ) ∧
        modTwo (sectionSpace L S) ≤ sectionSpace (modTwo L) S ∧
        t ≤ Nat.log 2 (rho L) ∧
        (∃ m : ℕ, 0 < m ∧ 2^t ∣ m ∧
          ∀ x ∈ spectrum (project L Sᶜ), ∀ y ∈ spectrum (sectionSpace L S),
            m * x * y ∈ spectrum L) ∧
        2^t * rho (project L Sᶜ) * rho (sectionSpace L S) ≤ rho L :=
  fun L S ↦ ⟨project_modTwo_le L Sᶜ,modTwo_sectionSpace_le L S,
    rank_loss_le_log_rho L Sᶜ,spectrum_cut_with_rank_loss L S,
    rank_loss_pow_mul_rho_project_mul_section_le L S⟩

/-- Any sequence of corresponding rational and binary coordinate minors. -/
theorem minorComparison :
    open Module in
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (L : Submodule ℚ (ι → ℚ))
      (M : Submodule ℚ (κ → ℚ)) (N : Submodule (ZMod 2) (κ → ZMod 2)),
      PairedMinor L M N →
        2 ^ distance (modTwo M) N * rho M ≤ rho L ∧
        d₂ M + Nat.log 2 (rho M) ≤ d₂ L + Nat.log 2 (rho L) :=
  fun _ _ _ h ↦ ⟨h.distance_mul_cap,h.rational.d₂_add_log_le⟩

/-- The binary specialization of the triangular bound under a normalized cap. -/
theorem triangularBound :
    open Module in
    ∀ {ι : Type} [Fintype ι] (D : ℕ) (L : Submodule ℚ (ι → ℚ)),
      AtMost L D → Triangular.tau (modTwo L) ≤ Nat.log 2 D :=
  fun _ _ h ↦ Triangular.tau_modTwo_le_log h

/-- Triangular length detects regularity and cannot increase under minors. -/
theorem triangularMinors :
    open Module in
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (U : Submodule (ZMod 2) (ι → ZMod 2))
      (V : Submodule (ZMod 2) (κ → ZMod 2)),
      Minor U V → Triangular.tau V ≤ Triangular.tau U ∧
        Triangular.tau (dual V) = Triangular.tau V ∧ (Triangular.tau V = 0 ↔ Regular V) :=
  fun _ V h ↦ ⟨Triangular.tau_minor_le h,Triangular.tau_dual V,
    Triangular.tau_eq_zero_iff⟩

end GroupOptimization.DeltaModularIP.Shared
