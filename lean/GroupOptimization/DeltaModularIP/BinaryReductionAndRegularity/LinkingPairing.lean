import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.Definitions
import GroupOptimization.DeltaModularIP.BinaryTools

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section Valuation

open Submodule

variable {p : ℕ} [Fact p.Prime]

private theorem linkingPairing_aux_index {E : Type} [AddCommGroup E] {k : ℕ}
    (P : Submodule ℤ E) (v : Fin k → E) (U : Fin k → Submodule ℤ E)
    (f : Fin k → E →ₗ[ℤ] ZMod p) (hv : ∀ i j, i ≤ j → v i ∈ U j)
    (hp : ∀ j u, u ∈ P → u ∈ U j → f j u = 0)
    (hu : ∀ i j, i < j → f j (v i) = 0) (hd : ∀ j, f j (v j) ≠ 0) :
    p ^ k ∣ P.toAddSubgroup.index := by
  let B := fun n : ℕ => span ℤ (v '' {i | i.val < n})
  let H := fun n => (P ⊔ B n).toAddSubgroup
  have hstep (j : Fin k) : p * (H (j.val + 1)).index ∣ (H j.val).index := by
    have hb : B j.val ≤ B (j.val + 1) :=
      span_mono (Set.image_mono (fun _ hi => Nat.lt_succ_of_lt hi))
    have hle : H j.val ≤ H (j.val + 1) := sup_le_sup_left hb P
    have hm : v j ∈ H (j.val + 1) :=
      mem_sup_right (subset_span ⟨j, Nat.lt_succ_self j.val, rfl⟩)
    let d := (H j.val).relIndex (H (j.val + 1))
    have hmem : d • v j ∈ P ⊔ B j.val := (H j.val).nsmul_relIndex_mem hm
    obtain ⟨a, ha, b, hb', he⟩ := mem_sup.mp hmem
    have hB : B j.val ≤ U j ⊓ LinearMap.ker (f j) := by
      apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨hv i j (le_of_lt (show i < j from hi)), hu i j hi⟩
    have ha' : a ∈ U j := by
      rw [eq_sub_of_add_eq he]
      exact (U j).sub_mem ((U j).nsmul_mem (hv j j le_rfl) _) (hB hb').1
    have div : p ∣ d := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      have hz := congrArg (f j) he
      rw [map_add, hp j a ha ha', LinearMap.mem_ker.mp (hB hb').2, zero_add,
        map_nsmul, nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz.symm).resolve_right (hd j)
    rw [← AddSubgroup.relIndex_mul_index hle]
    exact mul_dvd_mul_right div _
  have hdiv (n : ℕ) (hn : n ≤ k) : p ^ n * (H n).index ∣ P.toAddSubgroup.index := by
    induction n with
    | zero =>
      have hz : B 0 = ⊥ := by simp [B]
      simp [H, hz]
    | succ n ih =>
      rw [pow_succ, mul_assoc]
      exact (mul_dvd_mul_left _ (hstep ⟨n, hn⟩)).trans (ih (by omega))
  exact (dvd_mul_right _ _).trans (hdiv k le_rfl)

variable {ι : Type} {r k : ℕ} {A : Matrix ι (Fin r) ℤ}
  {x : Fin k → ι → ZMod p} {t : Fin k → Fin r → ZMod p} {I : Fin r → ι}

/-- Entrywise rational inclusion. -/
private def linkingPairing_aux_ratVec : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℚ) where
  toFun u i := u i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem linkingPairing_aux_ratVec_mem {v : ι → Fin r → ℤ} {S : Set ι} {u : Fin r → ℤ}
    (h : u ∈ span ℤ (v '' S)) : linkingPairing_aux_ratVec u ∈ span ℚ ((linkingPairing_aux_ratVec ∘ v) '' S) := by
  let U := (span ℚ ((linkingPairing_aux_ratVec ∘ v) '' S)).restrictScalars ℤ
  suffices hle : span ℤ (v '' S) ≤ U.comap linkingPairing_aux_ratVec from hle h
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact subset_span ⟨i, hi, rfl⟩

private theorem linkingPairing_aux_mem_integer_span_of_mem_rational_span {v : ι → Fin r → ℤ}
    (h : LinearIndependent ℚ (linkingPairing_aux_ratVec ∘ v)) {S : Set ι} {u : Fin r → ℤ}
    (hu : u ∈ span ℤ (Set.range v)) (hq : linkingPairing_aux_ratVec u ∈ span ℚ ((linkingPairing_aux_ratVec ∘ v) '' S)) :
    u ∈ span ℤ (v '' S) := by
  have he : Set.range v = (v '' S) ∪ (v '' Sᶜ) := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ]
  rw [he, span_union] at hu
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hu
  have hz : linkingPairing_aux_ratVec b = 0 := by
    apply disjoint_def.mp (h.disjoint_span_image (disjoint_compl_right (a := S))) _ _
      (linkingPairing_aux_ratVec_mem hb)
    rw [map_add] at hq
    exact (Submodule.add_mem_iff_right _ (linkingPairing_aux_ratVec_mem ha)).mp hq
  have hb0 : b = 0 := by
    funext i
    exact Int.cast_eq_zero.mp (congrFun hz i : (b i : ℚ) = 0)
  simpa [hb0] using ha

/-- The residue test associated to a row parameter. -/
private def linkingPairing_aux_test (s : Fin r → ZMod p) : (Fin r → ℤ) →ₗ[ℤ] ZMod p where
  toFun w := s ⬝ᵥ (fun i => (w i : ZMod p))
  map_add' u v := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp [dotProduct, Finset.mul_sum, mul_left_comm]

private def linkingPairing_aux_union (x : Fin k → ι → ZMod p) (j : Fin k) : Set ι :=
  ⋃ i ≤ j, support (x i)

private def linkingPairing_aux_space (A : Matrix ι (Fin r) ℤ) (x : Fin k → ι → ZMod p)
    (I : Fin r → ι) (j : Fin k) : Submodule ℤ (Fin r → ℤ) :=
  ((span ℚ (((overQ A).row ∘ I) '' (I ⁻¹' linkingPairing_aux_union x j))).restrictScalars ℤ).comap linkingPairing_aux_ratVec

variable [Fintype ι]

private def linkingPairing_aux_quot (A : Matrix ι (Fin r) ℤ) (x : ι → ZMod p) (j : Fin r) : ℤ :=
  (Aᵀ *ᵥ (fun e ↦ ((x e).val : ℤ))) j / (p : ℤ)

private theorem linkingPairing_aux_exact (h : TriangularList A x t) (i : Fin k) :
    (p : ℤ) • linkingPairing_aux_quot A (x i) = Aᵀ *ᵥ (fun e ↦ ((x i e).val : ℤ)) := by
  funext l
  apply Int.mul_ediv_cancel'
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have zero := Binary.mem_dual.mp (h.cycle i) _ (subset_span ⟨l,rfl⟩)
  simpa [mulVec,dotProduct] using zero

private theorem linkingPairing_aux_lattice (h : TriangularList A x t) (ha : AdaptedRowBasis A x I)
    (j : Fin k) (u : Fin r → ℤ) (hu : u ∈ span ℤ (Set.range (A.submatrix I id)ᵀ.col))
    (hq : u ∈ linkingPairing_aux_space A x I j) : linkingPairing_aux_test (t j) u = 0 := by
  have hi : LinearIndependent ℚ (linkingPairing_aux_ratVec ∘ (A.submatrix I id)ᵀ.col) := by
    apply Matrix.linearIndependent_cols_of_det_ne_zero
      (A := (A.submatrix I id)ᵀ.map (fun z => (z : ℚ)))
    rw [← Int.cast_det,det_transpose]
    exact Int.cast_ne_zero.mpr ha.1
  have hm := linkingPairing_aux_mem_integer_span_of_mem_rational_span (S := I ⁻¹' linkingPairing_aux_union x j) hi hu hq
  suffices hle : span ℤ ((A.submatrix I id)ᵀ.col '' (I ⁻¹' linkingPairing_aux_union x j)) ≤
      LinearMap.ker (linkingPairing_aux_test (t j)) from hle hm
  apply span_le.mpr
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨i,hs⟩ := Set.mem_iUnion.mp (show I l ∈ linkingPairing_aux_union x j from hl)
  obtain ⟨le,ne⟩ := Set.mem_iUnion.mp hs
  exact h.apart i j le (I l) ne

private theorem linkingPairing_aux_prefix (h : TriangularList A x t) (ha : AdaptedRowBasis A x I)
    (i j : Fin k) (hij : i ≤ j) : linkingPairing_aux_quot A (x i) ∈ linkingPairing_aux_space A x I j := by
  let V := span ℚ (((overQ A).row ∘ I) '' (I ⁻¹' linkingPairing_aux_union x j))
  change linkingPairing_aux_ratVec (linkingPairing_aux_quot A (x i)) ∈ V
  have he : (p : ℚ) • linkingPairing_aux_ratVec (linkingPairing_aux_quot A (x i)) =
      ∑ e, ((x i e).val : ℚ) • (overQ A).row e := by
    funext l
    have he' := congrArg (Int.cast : ℤ → ℚ) (congrFun (linkingPairing_aux_exact h i) l)
    simpa [linkingPairing_aux_ratVec,Finset.sum_apply,mulVec,dotProduct,mul_comm,overQ] using he'
  have hm : (p : ℚ) • linkingPairing_aux_ratVec (linkingPairing_aux_quot A (x i)) ∈ V := by
    rw [he]
    apply V.sum_mem
    intro e _
    by_cases hx : x i e = 0
    · simp [hx]
    apply V.smul_mem
    have sub : e ∈ linkingPairing_aux_union x j := Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hij,hx⟩⟩
    have cov : (overQ A).row e ∈ span ℚ ((overQ A).row '' (Set.range I ∩ linkingPairing_aux_union x j)) := by
      unfold linkingPairing_aux_union
      rw [ha.2 j]
      exact subset_span (Set.mem_image_of_mem _ sub)
    refine span_mono ?_ cov
    rintro _ ⟨_,⟨⟨l,rfl⟩,hl⟩,rfl⟩
    exact ⟨l,hl,rfl⟩
  have nz : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simpa [smul_smul,nz] using V.smul_mem (p : ℚ)⁻¹ hm

private theorem linkingPairing_aux_divides (h : TriangularList A x t) (ha : AdaptedRowBasis A x I) :
    (p : ℤ) ^ k ∣ (A.submatrix I id).det := by
  have nz : (A.submatrix I id)ᵀ.det ≠ 0 := by rw [det_transpose]; exact ha.1
  have hd := linkingPairing_aux_index (span ℤ (Set.range (A.submatrix I id)ᵀ.col))
    (fun i ↦ linkingPairing_aux_quot A (x i)) (linkingPairing_aux_space A x I)
    (fun j ↦ linkingPairing_aux_test (t j)) (linkingPairing_aux_prefix h ha) (linkingPairing_aux_lattice h ha) h.upper h.diagonal
  rw [Triangular.index_span_cols _ nz,det_transpose] at hd
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast]
  exact hd

private theorem linkingPairing_aux_exists {V : Submodule (ZMod p) (ι → ZMod p)}
    (h : Lift p A V) (x : Fin k → ι → ZMod p) :
    ∃ J, AdaptedRowBasis A x J := by
  obtain ⟨I,hi⟩ := (GroupConstrainedIP.MinorBounds.independent_iff_square
    (A.map (Int.castRingHom (ZMod p)))).mp h.1
  have nz : (A.submatrix I id).det ≠ 0 := by
    have hz : ((A.submatrix I id).det : ZMod p) ≠ 0 := by rw [Int.cast_det]; exact hi
    exact fun eq ↦ hz (by rw [eq,Int.cast_zero])
  have pres : Cap.Presents Aᵀ (row Aᵀ) := by
    refine ⟨(GroupConstrainedIP.MinorBounds.independent_iff_square
      (A.map (Int.castRingHom ℚ))).mpr ⟨I,?_⟩,rfl⟩
    have ne := (Int.cast_ne_zero (α := ℚ)).mpr nz
    rw [Int.cast_det] at ne
    exact ne
  let y : Fin k → ι → ZMod 2 := fun i e ↦ if x i e = 0 then 0 else 1
  obtain ⟨J,base⟩ := Triangular.exists_adapted pres y
  refine ⟨J,?_,fun j ↦ ?_⟩
  · have ne := base.nonsingular
    rw [← transpose_submatrix,det_transpose] at ne
    exact ne
  · have eq : Triangular.initialSupport y (j.val+1) = linkingPairing_aux_union x j := by
      ext e
      simp [Triangular.initialSupport,y,linkingPairing_aux_union,mem_support]
    apply le_antisymm (span_mono (Set.image_mono Set.inter_subset_right))
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    have mem := base.covers j e (eq.symm ▸ (show e ∈ linkingPairing_aux_union x j from he))
    rw [eq] at mem
    change (overQ A).row e ∈ span ℚ (((overQ A).row ∘ J) '' (J ⁻¹' linkingPairing_aux_union x j)) at mem
    refine span_mono ?_ mem
    rintro _ ⟨l,hl,rfl⟩
    exact ⟨_,⟨⟨l,rfl⟩,hl⟩,rfl⟩

private theorem linkingPairing_aux_length {V : Submodule (ZMod p) (ι → ZMod p)}
    (lift : Lift p A V) (h : TriangularList A x t) : k ≤ maxExponent p A := by
  obtain ⟨J,hJ⟩ := linkingPairing_aux_exists lift x
  have nz : magnitude Aᵀ J ≠ 0 := by
    rw [magnitude,← transpose_submatrix,det_transpose]
    exact Int.natAbs_ne_zero.mpr hJ.1
  have hd : p ^ k ∣ magnitude Aᵀ J := by
    have div := linkingPairing_aux_divides h hJ
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast] at div
    rw [magnitude,← transpose_submatrix,det_transpose]
    exact div
  apply le_trans (b := padicValNat p (magnitude Aᵀ J))
  · rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le nz).mp hd
  · apply le_csSup _ (show _ ∈ {c | ∃ I, magnitude Aᵀ I ≠ 0 ∧
        padicValNat p (magnitude Aᵀ I) = c} from ⟨J,nz,rfl⟩)
    exact (Set.finite_range (fun I ↦ padicValNat p (magnitude Aᵀ I))).bddAbove.mono
      (by rintro _ ⟨I,_,rfl⟩; exact ⟨I,rfl⟩)

end Valuation

private theorem linkingPairing_aux_family {m : ℕ} {X : Fin m → Type}
    [∀ i, Fintype (X i)] (V : ∀ i, BinarySpace (X i)) (h : ∀ i, ¬ Regular (V i)) :
    m ≤ Triangular.sigma (familySum V) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    let W := familySum (fun i : Fin m ↦ V i.succ)
    let f : X 0 ⊕ (Σ i : Fin m, X i.succ) → Σ i, X i :=
      Sum.elim (Sigma.mk 0) (fun a ↦ ⟨a.1.succ,a.2⟩)
    have eq : Replication.copies (familySum V) f = Binary.directSum (V 0) W := by
      ext y
      rw [Binary.mem_directSum]
      constructor
      · rintro ⟨x,hx,rfl⟩
        change x ∈ familySum V at hx
        rw [familySum,Submodule.mem_iInf] at hx
        exact ⟨hx 0,(Submodule.mem_iInf _).mpr (fun i ↦ hx i.succ)⟩
      · rintro ⟨h₀,h₁⟩
        let x : ∀ i, X i → ZMod 2 :=
          Fin.cases (y ∘ Sum.inl) (fun i a ↦ y (.inr ⟨i,a⟩))
        refine ⟨fun a ↦ x a.1 a.2, (Submodule.mem_iInf _).mpr ?_, ?_⟩
        · intro i
          change x i ∈ V i
          cases i using Fin.cases with
          | zero => exact h₀
          | succ i => exact (Submodule.mem_iInf _).mp h₁ i
        · funext a
          rcases a with a | ⟨i,a⟩ <;> rfl
    have lower : m ≤ Triangular.sigma W := ih _ (fun i ↦ h i.succ)
    have upper := Triangular.sigma_copies_le (familySum V) f
    rw [eq] at upper
    exact (lt_of_le_of_lt lower (Triangular.sigma_lt_directSum (h 0) W)).trans_le upper

section PrimePairing

open Submodule

variable {p : ℕ} [Fact p.Prime] {ι κ : Type} {r s : ℕ}
  {A : Matrix (Fin r) ι ℤ} {x y : ι → ZMod p} {t : Fin r → ZMod p}

private def linkingPairing_aux_rows (p : ℕ) [Fact p.Prime] (A : Matrix (Fin r) ι ℤ) :=
  span (ZMod p) (Set.range (A.map (Int.castRingHom (ZMod p))).row)

private def linkingPairing_aux_lifts (A : Matrix (Fin r) ι ℤ) (U : Submodule (ZMod p) (ι → ZMod p)) :=
  LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row ∧ linkingPairing_aux_rows p A = U

private def linkingPairing_aux_cc (A : Matrix (Fin r) ι ℤ) (t : Fin r → ZMod p) :=
  t ᵥ* A.map (Int.castRingHom (ZMod p))

private def linkingPairing_aux_dig (x : ι → ZMod p) : ι → ℤ := fun i ↦ (x i).val

private def linkingPairing_aux_div [Fintype ι] (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod p) :=
  fun i ↦ (A *ᵥ linkingPairing_aux_dig x) i / (p : ℤ)

private def linkingPairing_aux_lk [Fintype ι] (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod p)
    (t : Fin r → ZMod p) := t ⬝ᵥ (fun i ↦ (linkingPairing_aux_div A x i : ZMod p))

@[local simp] private theorem linkingPairing_aux_cast_digits (x : ι → ZMod p) (e : ι) :
    (linkingPairing_aux_dig x e : ZMod p) = x e := by simp [linkingPairing_aux_dig]

private theorem linkingPairing_aux_mem_rowSpace_iff :
    y ∈ linkingPairing_aux_rows p A ↔ ∃ t, linkingPairing_aux_cc A t = y := by
  simp only [linkingPairing_aux_rows, mem_span_range_iff_exists_fun, linkingPairing_aux_cc, vecMul_eq_sum]
  rfl

private theorem linkingPairing_aux_cocycle_mem (A : Matrix (Fin r) ι ℤ) (t : Fin r → ZMod p) :
    linkingPairing_aux_cc A t ∈ linkingPairing_aux_rows p A :=
  linkingPairing_aux_mem_rowSpace_iff.mpr ⟨t, rfl⟩

private theorem linkingPairing_aux_injective {U : Submodule (ZMod p) (ι → ZMod p)} (h : linkingPairing_aux_lifts A U) :
    Function.Injective (linkingPairing_aux_cc (p := p) A) := by
  intro s t he
  have hz : (s - t) ᵥ* A.map (Int.castRingHom (ZMod p)) = 0 := by
    rw [sub_vecMul, sub_eq_zero]
    exact he
  rw [vecMul_eq_sum] at hz
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp h.1 (s - t) hz))

variable [Fintype ι]

private theorem linkingPairing_aux_cycle_iff :
    x ∈ Binary.dual (linkingPairing_aux_rows p A) ↔ A.map (Int.castRingHom (ZMod p)) *ᵥ x = 0 := by
  constructor
  · intro h
    exact funext fun i => Binary.mem_dual.mp h _ (subset_span ⟨i, rfl⟩)
  · intro h
    apply Binary.mem_dual.mpr
    intro y hy
    obtain ⟨t, rfl⟩ := linkingPairing_aux_mem_rowSpace_iff.mp hy
    rw [linkingPairing_aux_cc, ← dotProduct_mulVec, h, dotProduct_zero]

private theorem linkingPairing_aux_exact_div (hx : x ∈ Binary.dual (linkingPairing_aux_rows p A)) :
    (p : ℤ) • linkingPairing_aux_div A x = A *ᵥ linkingPairing_aux_dig x := by
  funext i
  apply Int.mul_ediv_cancel'
  have hi : (((A *ᵥ linkingPairing_aux_dig x) i : ℤ) : ZMod p) = 0 := by
    simpa [mulVec, dotProduct] using congrFun (linkingPairing_aux_cycle_iff.mp hx) i
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi

omit [Fintype ι] in
private theorem linkingPairing_aux_local (hi : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row) :
    BinaryTools.LocalLift (overQ Aᵀ) (linkingPairing_aux_rows p A) ∧
    ∀ t : Fin r → ZMod p, BinaryTools.parameter (overQ Aᵀ) (linkingPairing_aux_cc A t) = t := by
  have e : (overQ Aᵀ).map (reduceRat p) = (A.map (Int.castRingHom (ZMod p)))ᵀ := by
    ext i j
    simp [overQ,reduceRat]
  have hi' : LinearIndependent (ZMod p) ((overQ Aᵀ).map (reduceRat p)).col := by
    rw [e]
    exact hi
  refine ⟨⟨fun i j ↦ by simp [overQ],hi',?_⟩,?_⟩
  · rw [BinaryTools.cocycles,range_mulVecLin,e,col_transpose]
    rfl
  · intro t
    have eq : linkingPairing_aux_cc A t = (overQ Aᵀ).map (reduceRat p) *ᵥ t := by
      rw [e,mulVec_transpose]
      rfl
    rw [BinaryTools.parameter,eq]
    exact leftInverse_invFun (Matrix.mulVec_injective_iff.mpr hi') t

private theorem linkingPairing_aux_numerator (t : Fin r → ZMod p)
    {u : ι → ℤ} {w : Fin r → ℤ} (hw : (p : ℤ) • w = A *ᵥ u) :
    reduceRat p (((fun e ↦ (u e : ℚ)) ⬝ᵥ
      (overQ Aᵀ *ᵥ (fun i ↦ ((t i).val : ℚ)))) / p) =
        t ⬝ᵥ (fun i ↦ (w i : ZMod p)) := by
  have q : overQ Aᵀ = (overQ A)ᵀ := rfl
  have prod : overQ A *ᵥ (fun e ↦ (u e : ℚ)) = (p : ℚ) • (fun i ↦ (w i : ℚ)) := by
    funext i
    simpa [overQ,mulVec,dotProduct] using congrArg (Int.cast : ℤ → ℚ) (congrFun hw.symm i)
  have nonzero : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [q,dotProduct_mulVec, vecMul_transpose,prod,smul_dotProduct,smul_eq_mul,
    mul_div_cancel_left₀ _ nonzero,dotProduct_comm]
  have cast : ((fun i ↦ ((t i).val : ℚ)) ⬝ᵥ (fun i ↦ (w i : ℚ))) =
      ((linkingPairing_aux_dig t ⬝ᵥ w : ℤ) : ℚ) := by simp [linkingPairing_aux_dig,dotProduct]
  have red (z : ℤ) : reduceRat p (z : ℚ) = z := by simp [reduceRat]
  rw [cast,red]
  simp [dotProduct]

private theorem linkingPairing_aux_eq_local
    (hi : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row)
    (hx : x ∈ Binary.dual (linkingPairing_aux_rows p A)) (t : Fin r → ZMod p) :
    linkingPairing_aux_lk A x t = BinaryTools.lk (overQ Aᵀ) x (linkingPairing_aux_cc A t) := by
  simp only [BinaryTools.lk,(linkingPairing_aux_local hi).2]
  simpa only [linkingPairing_aux_lk,linkingPairing_aux_dig,Int.cast_natCast] using (linkingPairing_aux_numerator t (linkingPairing_aux_exact_div hx)).symm

private theorem linkingPairing_aux_eq_of_multiple
    (hi : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row)
    (hx : x ∈ Binary.dual (linkingPairing_aux_rows p A))
    {u : ι → ℤ} (hu : ∀ e, (u e : ZMod p) = x e)
    (hs : ∀ e, linkingPairing_aux_cc A t e ≠ 0 → u e = 0) {w : Fin r → ℤ}
    (hw : (p : ℤ) • w = A *ᵥ u) :
    linkingPairing_aux_lk A x t = t ⬝ᵥ (fun i => (w i : ZMod p)) := by
  rw [linkingPairing_aux_eq_local hi hx]
  apply Eq.trans _ (linkingPairing_aux_numerator t hw)
  apply liftsOfCycles _ _ (linkingPairing_aux_local hi).1 _ _ hx (linkingPairing_aux_cocycle_mem A t)
  · intro e
    simp [reduceRat,hu]
  · exact Set.disjoint_left.mpr fun e he hy ↦ he (by simp [hs e hy])
  · rw [(linkingPairing_aux_local hi).2]
    intro i
    rw [reduceRat,Rat.num_natCast,Rat.den_natCast]
    simp

private theorem linkingPairing_aux_exists_lift (U : Submodule (ZMod p) (ι → ZMod p)) :
    ∃ (r : ℕ) (A : Matrix (Fin r) ι ℤ), linkingPairing_aux_lifts A U := by
  let b := finBasis (ZMod p) U
  let A := Matrix.of fun i => linkingPairing_aux_dig (b i).val
  have he : (A.map (Int.castRingHom (ZMod p))).row = U.subtype ∘ b := by
    funext i e
    exact linkingPairing_aux_cast_digits (b i).val e
  refine ⟨_, A, ?_, ?_⟩
  · rw [he]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  · rw [linkingPairing_aux_rows, he, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]

variable {V : Submodule (ZMod p) (κ → ZMod p)} {C : Set ι} {f : κ → ι}

private def linkingPairing_aux_Pinned (A : Matrix (Fin r) ι ℤ) (C : Set ι) (t : Fin r → ZMod p) : Prop :=
  ∀ e ∈ C, linkingPairing_aux_cc A t e = 0

private def linkingPairing_aux_Restriction (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod p) (κ → ZMod p)) : Prop :=
  ∀ y, y ∈ V ↔ ∃ t, linkingPairing_aux_Pinned A C t ∧ linkingPairing_aux_cc A t ∘ f = y

private theorem linkingPairing_aux_vecMul_select (x : ι → ZMod p) (f : κ → ι) :
    x ᵥ* (Triangular.select f).map (Int.castRingHom (ZMod p)) = x ∘ f := by
  classical
  funext j
  simp [vecMul, dotProduct, Triangular.select]

variable [Fintype κ]

private theorem linkingPairing_aux_range [Fintype C] (h : linkingPairing_aux_Restriction A C f V)
    {x : κ → ZMod p} (hx : x ∈ dual V) :
    let R := A.map (Int.castRingHom (ZMod p))
    let D := R * (Triangular.select (Subtype.val : C → ι)).map (Int.castRingHom (ZMod p))
    let J := R * (Triangular.select f).map (Int.castRingHom (ZMod p))
    J *ᵥ x ∈ LinearMap.range D.mulVecLin := by
  intro R D J
  rw [← Binary.dual_dual (LinearMap.range _)]
  apply Binary.mem_dual.mpr
  intro t ht
  have hp : linkingPairing_aux_Pinned A C t := by
    have hz : t ᵥ* D = 0 := by
      funext i
      rw [range_mulVecLin] at ht
      rw [vecMul, dotProduct_comm]
      exact Binary.mem_dual.mp ht _ (subset_span ⟨i, rfl⟩)
    unfold D at hz
    rw [← vecMul_vecMul, linkingPairing_aux_vecMul_select] at hz
    exact fun e he => congrFun hz ⟨e, he⟩
  unfold J
  rw [dotProduct_mulVec, ← vecMul_vecMul, linkingPairing_aux_vecMul_select]
  exact Binary.mem_dual.mp hx _ ((h _).mpr ⟨t, hp, rfl⟩)

private theorem linkingPairing_aux_correction [Fintype C] (h : linkingPairing_aux_Restriction A C f V) :
    ∃ K : Matrix C κ ℤ, ∀ x ∈ dual V,
      ((Triangular.select f - Triangular.select (Subtype.val : C → ι) * K).map (Int.castRingHom (ZMod p))) *ᵥ x ∈
        dual (linkingPairing_aux_rows p A) := by
  classical
  let R := A.map (Int.castRingHom (ZMod p))
  let D := R * (Triangular.select (Subtype.val : C → ι)).map (Int.castRingHom (ZMod p))
  let J := R * (Triangular.select f).map (Int.castRingHom (ZMod p))
  obtain ⟨lift, hp⟩ := D.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    D.mulVecLin.range_rangeRestrict
  obtain ⟨q, hq⟩ := lift.exists_extend
  let N := LinearMap.toMatrix' (q.comp J.mulVecLin)
  let K := Matrix.of fun i => linkingPairing_aux_dig (N i)
  have hk : K.map (Int.castRingHom (ZMod p)) = N := by
    ext i j
    exact linkingPairing_aux_cast_digits _ _
  refine ⟨K, ?_⟩
  intro x hx
  let y : LinearMap.range D.mulVecLin := ⟨J *ᵥ x, linkingPairing_aux_range h hx⟩
  have he : N *ᵥ x = lift y := by
    unfold N
    rw [LinearMap.toMatrix'_mulVec]
    exact DFunLike.congr_fun hq y
  apply (linkingPairing_aux_cycle_iff (p := p) (A := A)).mpr
  rw [Matrix.map_sub, Matrix.map_mul, hk, sub_mulVec, mulVec_sub,
    ← mulVec_mulVec, he, mulVec_mulVec, mulVec_mulVec, sub_eq_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun hp y).symm
  exact map_sub _

private structure linkingPairing_aux_CycleMap (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : Submodule (ZMod p) (κ → ZMod p)) (H : Matrix ι κ ℤ) : Prop where
  support : ∀ e ∉ C, ∀ j, f j ≠ e → H e j = 0
  read : ∀ t, linkingPairing_aux_Pinned A C t →
    linkingPairing_aux_cc A t ᵥ* H.map (Int.castRingHom (ZMod p)) = linkingPairing_aux_cc A t ∘ f
  cycle : ∀ x ∈ dual V, H.map (Int.castRingHom (ZMod p)) *ᵥ x ∈ dual (linkingPairing_aux_rows p A)

private theorem linkingPairing_aux_map (h : linkingPairing_aux_Restriction A C f V) :
    ∃ H, linkingPairing_aux_CycleMap A C f V H ∧ ∀ j, f j ∉ C → H (f j) j = 1 := by
  classical
  obtain ⟨K, hK⟩ := linkingPairing_aux_correction h
  refine ⟨_, ⟨?_, ?_, hK⟩, ?_⟩
  · intro e he j hj
    have hz (i : C) : (i.val : ι) ≠ e := fun hi => he (hi ▸ i.property)
    simp [Triangular.select, Matrix.mul_apply, hj, hz]
  · intro t ht
    have hz : linkingPairing_aux_cc A t ∘ (Subtype.val : C → ι) = 0 := funext fun i => ht _ i.property
    rw [Matrix.map_sub, Matrix.map_mul, vecMul_sub, ← vecMul_vecMul,
      linkingPairing_aux_vecMul_select, linkingPairing_aux_vecMul_select, hz, zero_vecMul, sub_zero]
    exact map_sub _

  · intro j hj
    have hz (i : C) : (i.val : ι) ≠ f j := fun hi ↦ hj (hi ▸ i.property)
    simp [Triangular.select, Matrix.mul_apply, hz]

variable {H : Matrix ι κ ℤ} {P : Matrix (Fin s) (Fin r) ℤ}

private theorem linkingPairing_aux_vanish (h : linkingPairing_aux_CycleMap A C f V H) {x : κ → ZMod p}
    {t : Fin r → ZMod p} (hp : linkingPairing_aux_Pinned A C t) (hd : Apart x (linkingPairing_aux_cc A t ∘ f)) :
    ∀ e, linkingPairing_aux_cc A t e ≠ 0 → (H *ᵥ linkingPairing_aux_dig x) e = 0 := by
  intro e he
  apply Finset.sum_eq_zero
  intro j _
  by_cases hje : f j = e
  · have hx : x j = 0 := by
      by_contra hn
      exact he (hje ▸ (show linkingPairing_aux_cc A t (f j) = 0 from hd j hn))
    simp [linkingPairing_aux_dig, hx]
  · simp [h.support e (fun hC => he (hp e hC)) j hje]

omit [Fintype ι] in
private theorem linkingPairing_aux_cast_product (H : Matrix ι κ ℤ) (x : κ → ZMod p) (e : ι) :
    (((H *ᵥ linkingPairing_aux_dig x) e : ℤ) : ZMod p) =
      (H.map (Int.castRingHom (ZMod p)) *ᵥ x) e := by
  simp [mulVec, dotProduct]

private theorem linkingPairing_aux_transfer
    (hi : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row)
    (h : linkingPairing_aux_CycleMap A C f V H) (hl : linkingPairing_aux_lifts (P * A * H) V)
    {x : κ → ZMod p} (hx : x ∈ dual V) {t : Fin s → ZMod p}
    (hp : linkingPairing_aux_Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod p))))
    (hd : Apart x (linkingPairing_aux_cc (P * A * H) t)) :
    let u := t ᵥ* P.map (Int.castRingHom (ZMod p))
    let y := H.map (Int.castRingHom (ZMod p)) *ᵥ x
    Apart y (linkingPairing_aux_cc A u) ∧ linkingPairing_aux_lk A y u = linkingPairing_aux_lk (P * A * H) x t := by
  intro u y
  have hr : linkingPairing_aux_cc (P * A * H) t = linkingPairing_aux_cc A u ∘ f := by
    rw [linkingPairing_aux_cc, Matrix.map_mul, Matrix.map_mul, ← vecMul_vecMul, ← vecMul_vecMul]
    exact h.read u hp
  rw [hr] at hd
  have hv := linkingPairing_aux_vanish h hp hd
  have hd' : Apart y (linkingPairing_aux_cc A u) := by
    intro e he
    by_contra hn
    exact he ((linkingPairing_aux_cast_product H x e).symm.trans (by rw [hv e hn, Int.cast_zero]))
  refine ⟨hd', ?_⟩
  have hy : y ∈ dual (linkingPairing_aux_rows p A) := h.cycle x hx
  have he (i : Fin r) : (p : ℤ) ∣ (A *ᵥ H *ᵥ linkingPairing_aux_dig x) i := by
    have he' : (((A *ᵥ H *ᵥ linkingPairing_aux_dig x) i : ℤ) : ZMod p) = 0 := by
      have hcast : (Int.castRingHom (ZMod p)) ∘ (H *ᵥ linkingPairing_aux_dig x) = y :=
        funext (linkingPairing_aux_cast_product H x)
      change (Int.castRingHom (ZMod p)) _ = 0
      rw [RingHom.map_mulVec, hcast]
      exact congrFun (linkingPairing_aux_cycle_iff.mp hy) i
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he'
  choose w hw using he
  have hw' : (p : ℤ) • w = A *ᵥ H *ᵥ linkingPairing_aux_dig x := (funext hw).symm
  have hc : x ∈ dual (linkingPairing_aux_rows p (P * A * H)) := by rw [hl.2]; exact hx
  have hhalf : linkingPairing_aux_div (P * A * H) x = P *ᵥ w := by
    have h2 : (p : ℤ) • linkingPairing_aux_div (P * A * H) x = (p : ℤ) • P *ᵥ w := by
      rw [linkingPairing_aux_exact_div hc, ← mulVec_smul, hw', mulVec_mulVec, mulVec_mulVec]
    exact funext fun i => mul_left_cancel₀ (show (p : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (congrFun h2 i)
  rw [linkingPairing_aux_eq_of_multiple hi hy (linkingPairing_aux_cast_product H x) hv hw', linkingPairing_aux_lk, hhalf]
  rw [← dotProduct_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

private theorem linkingPairing_aux_parameters (h : linkingPairing_aux_CycleMap A C f V H) (res : linkingPairing_aux_Restriction A C f V) :
    ∃ (s : ℕ) (P : Matrix (Fin s) (Fin r) ℤ), linkingPairing_aux_lifts (P * A * H) V ∧
      ∀ t : Fin s → ZMod p, linkingPairing_aux_Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod p))) := by
  obtain ⟨s, B, hB⟩ := linkingPairing_aux_exists_lift V
  let M := B.map (Int.castRingHom (ZMod p))
  have hm (i : Fin s) : M.row i ∈ V := by
    rw [← hB.2]
    exact subset_span ⟨i, rfl⟩
  choose u hp he using fun i ↦ (res _).mp (hm i)
  let P := Matrix.of fun i ↦ linkingPairing_aux_dig (u i)
  have hP : P.map (Int.castRingHom (ZMod p)) = Matrix.of u := by
    ext i j
    exact linkingPairing_aux_cast_digits _ _
  have hM : (P * A * H).map (Int.castRingHom (ZMod p)) = M := by
    rw [Matrix.map_mul, Matrix.map_mul, hP]
    ext i j
    exact congrFun ((h.read _ (hp i)).trans (he i)) j
  refine ⟨s, P, ?_, ?_⟩
  · rw [linkingPairing_aux_lifts, linkingPairing_aux_rows, hM]
    exact hB
  · intro t
    rw [hP]
    intro e hC
    rw [linkingPairing_aux_cc, vecMul_vecMul]
    have hz : ((Matrix.of u) * A.map (Int.castRingHom (ZMod p))).col e = 0 :=
      funext fun i ↦ hp i _ hC
    exact (congrArg (dotProduct t) hz).trans (dotProduct_zero _)

omit [Fintype ι] in
private theorem linkingPairing_aux_coordinates {U : Submodule (ZMod p) (ι → ZMod p)}
    (h : linkingPairing_aux_lifts A U) : ∃ g : (Fin r → ZMod p) ≃ₗ[ZMod p] U,
      ∀ t, (g t).val = linkingPairing_aux_cc A t := by
  let g := (A.map (Int.castRingHom (ZMod p))).vecMulLinear.codRestrict U
    (fun t ↦ h.2 ▸ linkingPairing_aux_cocycle_mem A t)
  refine ⟨LinearEquiv.ofBijective g ⟨?_,?_⟩,fun _ ↦ rfl⟩
  · exact fun _ _ e ↦ linkingPairing_aux_injective h (congrArg Subtype.val e)
  · intro u
    obtain ⟨t,ht⟩ := linkingPairing_aux_mem_rowSpace_iff.mp (h.2.symm ▸ u.property : u.val ∈ linkingPairing_aux_rows p A)
    exact ⟨t,Subtype.ext ht⟩

private theorem linkingPairing_aux_restrict {U : Submodule (ZMod p) (ι → ZMod p)}
    (h : linkingPairing_aux_lifts A U) (minor : CoordinateMinor U V) :
    ∃ (s : ℕ) (B : Matrix κ (Fin s) ℤ), Lift p B V ∧ RestrictsPairing U Aᵀ V B := by
  obtain ⟨Y,g,hg⟩ := minor
  let f : κ → ι := fun j ↦ (g j).val
  have off (j) : f j ∉ Y := (g j).property
  have inj : Injective f := fun _ _ e ↦ g.injective (Subtype.ext e)
  have res : linkingPairing_aux_Restriction A Y f V := by
    intro y
    rw [← hg]
    constructor
    · rintro ⟨_,⟨v,⟨hv,hz⟩,rfl⟩,rfl⟩
      obtain ⟨t,rfl⟩ := linkingPairing_aux_mem_rowSpace_iff.mp (h.2.symm ▸ hv : v ∈ linkingPairing_aux_rows p A)
      exact ⟨t,fun e he ↦ congrFun (LinearMap.mem_ker.mp hz)
        ⟨e, fun he' ↦ he' he⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      refine ⟨_,⟨linkingPairing_aux_cc A t,⟨h.2 ▸ linkingPairing_aux_cocycle_mem A t,LinearMap.mem_ker.mpr ?_⟩,rfl⟩,rfl⟩
      exact funext fun e ↦ ht _ (not_not.mp e.property)
  obtain ⟨H,hm,hone⟩ := linkingPairing_aux_map res
  obtain ⟨s,P,hl,hp⟩ := linkingPairing_aux_parameters hm res
  let B := P * A * H
  let R := P.map (Int.castRingHom (ZMod p))
  obtain ⟨a,ha⟩ := linkingPairing_aux_coordinates h
  obtain ⟨b,hb⟩ := linkingPairing_aux_coordinates hl
  let c : dual V →ₗ[ZMod p] dual U :=
    ((H.map (Int.castRingHom (ZMod p))).mulVecLin.comp (dual V).subtype).codRestrict _
      (fun x ↦ h.2 ▸ hm.cycle x.val x.property)
  let d : V →ₗ[ZMod p] U := a.toLinearMap.comp (R.vecMulLinear.comp b.symm.toLinearMap)
  have hc (x : dual V) : (c x).val ∘ f = x.val := by
    funext j
    change ∑ k, (H.map (Int.castRingHom (ZMod p))) (f j) k * x.val k = _
    rw [Finset.sum_eq_single j]
    · simp [hone j (off j)]
    · intro k _ hk
      simp [hm.support _ (off j) k (fun e ↦ hk (inj e))]
    · simp
  have hd (y : V) : (d y).val ∘ f = y.val := by
    change (a (b.symm y ᵥ* R)).val ∘ f = _
    rw [ha, ← hm.read _ (hp (b.symm y))]
    have eq := hb (b.symm y)
    rw [b.apply_symm_apply,linkingPairing_aux_cc,Matrix.map_mul,Matrix.map_mul,← vecMul_vecMul,
      ← vecMul_vecMul] at eq
    exact eq.symm
  refine ⟨s,Bᵀ,hl,c,d,?_,?_,?_⟩
  · intro x y eq
    exact Subtype.ext ((hc x).symm.trans (by rw [eq, hc]))
  · intro x y eq
    exact Subtype.ext ((hd x).symm.trans (by rw [eq, hd]))
  · intro x y u t hu ht apart
    have eu : b u = y := Subtype.ext ((hb u).trans hu)
    have et : t = u ᵥ* R := by
      apply a.injective
      have et' : a t = d y := Subtype.ext ((ha t).trans ht)
      rw [et',← eu]
      change a (b.symm (b u) ᵥ* R) = _
      rw [b.symm_apply_apply]
    subst t
    rw [← hu] at apart
    have tr := linkingPairing_aux_transfer h.1 hm hl x.property (hp u) apart
    rw [← ht]
    exact ⟨tr.1,tr.2.symm⟩

end PrimePairing

section PairingCorrection

variable {r s : ℕ} {A : Matrix (Fin r) E ℤ} {V : BinarySpace E}

omit [Fintype E] in
private theorem linkingPairing_aux_correct_mod (A D : Matrix (Fin r) E ℤ) :
    (A + (2 : ℤ) • D).map (Int.castRingHom (ZMod 2)) =
      A.map (Int.castRingHom (ZMod 2)) := by
  ext i j
  simp [show (2 : ZMod 2) = 0 by decide]

private theorem linkingPairing_aux_correct (A D : Matrix (Fin r) E ℤ) (x : E → ZMod 2)
    (t : Fin r → ZMod 2) :
    Triangular.pairing (A + (2 : ℤ) • D) x t =
      Triangular.pairing A x t + t ⬝ᵥ (D.map (Int.castRingHom (ZMod 2)) *ᵥ x) := by
  rw [Triangular.pairing,Triangular.pairing,← dotProduct_add]
  congr 1
  funext i
  have eq : Triangular.halfCycle (A + (2 : ℤ) • D) x i =
      Triangular.halfCycle A x i + (D *ᵥ Triangular.digits x) i := by
    rw [Triangular.halfCycle,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Triangular.halfCycle]
    omega
  simp [eq,mulVec,dotProduct]

private theorem linkingPairing_aux_combine (P : Matrix (Fin s) (Fin r) ℤ) (h : Triangular.Lifts A V)
    (hl : Triangular.Lifts (P * A) V)
    {x : E → ZMod 2} (hx : x ∈ Binary.dual (Binary.rowSpace A)) (t : Fin s → ZMod 2)
    (hd : Triangular.Apart x (Triangular.cocycle A (t ᵥ* P.map (Int.castRingHom (ZMod 2))))) :
    Triangular.pairing (P * A) x t =
      Triangular.pairing A x (t ᵥ* P.map (Int.castRingHom (ZMod 2))) := by
  have er : finrank (ZMod 2) V = r := by
    rw [← h.2, Binary.rowSpace,finrank_span_eq_card h.1,Fintype.card_fin]
  have es : finrank (ZMod 2) V = s := by
    rw [← hl.2, Binary.rowSpace,finrank_span_eq_card hl.1,Fintype.card_fin]
  have sr := es.symm.trans er
  clear es er
  subst s
  let R := P.map (Int.castRingHom (ZMod 2))
  have unit : IsUnit R := by
    apply Matrix.vecMul_injective_iff_isUnit.mp
    intro u v eq
    apply hl.cocycle_injective
    rw [Triangular.cocycle,Triangular.cocycle,Matrix.map_mul,← vecMul_vecMul,← vecMul_vecMul]
    exact congrArg (fun a ↦ a ᵥ* A.map (Int.castRingHom (ZMod 2))) eq
  have nonzero : reduceRat 2 (overQ Pᵀ).det ≠ 0 := by
    have e : (overQ Pᵀ).det = (P.det : ℚ) := by
      change (Pᵀ.map (fun z ↦ (z : ℚ))).det = _
      rw [← Int.cast_det,det_transpose]
    have eq : reduceRat 2 (P.det : ℚ) = R.det := by
      rw [show R.det = (P.det : ZMod 2) by rw [Int.cast_det]; rfl]
      simp [reduceRat]
    rw [e,eq]
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp unit).ne_zero
  have m := changesOfColumns _ _ (linkingPairing_aux_local h.1).1 (overQ Pᵀ)
    (fun i j ↦ by simp [overQ]) nonzero
  have hx' : x ∈ Binary.dual (Binary.rowSpace (P * A)) := by rw [hl.2,← h.2]; exact hx
  have y := linkingPairing_aux_cocycle_mem A (t ᵥ* R)
  have transfer := m.2.2.2.1 x hx _ y (Set.disjoint_left.mpr fun e he hy ↦ hy (hd e he))
  have changeBasis : overQ (P * A)ᵀ = overQ Aᵀ * overQ Pᵀ := by
    rw [transpose_mul,overQ,Matrix.map_mul]; rfl
  have word : linkingPairing_aux_cc (P * A) t = linkingPairing_aux_cc A (t ᵥ* R) := by
    rw [linkingPairing_aux_cc,Matrix.map_mul,← vecMul_vecMul]; rfl
  change linkingPairing_aux_lk (P * A) x t = linkingPairing_aux_lk A x (t ᵥ* R)
  rw [linkingPairing_aux_eq_local hl.1 hx',linkingPairing_aux_eq_local h.1 hx,changeBasis,word]
  exact transfer

private theorem linkingPairing_aux_bilinear (h : Triangular.Lifts A V) :
    Regular V ↔ BilinearOnDisjoint V Aᵀ := by
  constructor
  · intro reg
    obtain ⟨s,B,hl,he⟩ := Triangular.exists_optimal V
    have zero := Triangular.maxLength_eq_zero_iff.mp
      (he.trans (Triangular.tau_eq_zero_iff.mpr reg))
    let R := A.map (Int.castRingHom (ZMod 2))
    have hm (i : Fin r) : R.row i ∈ Binary.rowSpace B := by
      rw [hl.2,← h.2]
      exact Submodule.subset_span ⟨i,rfl⟩
    choose u hu using fun i ↦ Triangular.mem_rowSpace_iff.mp (hm i)
    let P := Matrix.of fun i ↦ Triangular.digits (u i)
    have eP : P.map (Int.castRingHom (ZMod 2)) = Matrix.of u := by
      ext i j
      exact Triangular.cast_digits _ _
    have eq : (P * B).map (Int.castRingHom (ZMod 2)) = R := by
      rw [Matrix.map_mul,eP]
      ext i j
      exact congrFun (hu i) j
    have div (i : Fin r) (j : E) : (2 : ℤ) ∣ A i j - (P * B) i j := by
      have hz : ((A i j - (P * B) i j : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_sub,sub_eq_zero]
        exact congrArg (fun M ↦ M i j) eq.symm
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    choose d hd using div
    let D := Matrix.of d
    have eA : A = P * B + (2 : ℤ) • D := by
      ext i j
      exact (sub_eq_iff_eq_add'.mp (hd i j))
    let Z := D.map (Int.castRingHom (ZMod 2))
    let b : (Fin r → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      Matrix.toLinearMap₂' (ZMod 2) Z
    refine ⟨b.flip.comp (dual V).subtype,?_⟩
    intro x t apart
    have hx : x.val ∈ Binary.dual (Binary.rowSpace B) := by rw [hl.2]; exact x.property
    have hc : Triangular.cocycle B (t ᵥ* P.map (Int.castRingHom (ZMod 2))) =
        cocycle Aᵀ t := by
      rw [Triangular.cocycle,vecMul_vecMul,← Matrix.map_mul,eq]
      rfl
    have hz := zero _ hx _ (hc.symm ▸ apart)
    change Triangular.pairing A x.val t = b t x.val
    have hl' : Triangular.Lifts (P * B) V := by
      rw [Triangular.Lifts,Binary.rowSpace,eq]
      exact h
    rw [eA,linkingPairing_aux_correct,linkingPairing_aux_combine P hl hl' hx t (hc.symm ▸ apart),hz,zero_add]
    exact (Matrix.toLinearMap₂'_apply' Z t x.val).symm
  · rintro ⟨b,hb⟩
    obtain ⟨c,hc⟩ := b.exists_extend
    let Z := LinearMap.toMatrix₂' (ZMod 2) (-c.flip)
    let D := Matrix.of fun i ↦ Triangular.digits (Z i)
    have eD : D.map (Int.castRingHom (ZMod 2)) = Z := by
      ext i j
      exact Triangular.cast_digits _ _
    have hl : Triangular.Lifts (A + (2 : ℤ) • D) V := by
      rw [Triangular.Lifts,Binary.rowSpace,linkingPairing_aux_correct_mod]
      exact h
    apply hl.regular_of_zero
    apply Triangular.maxLength_eq_zero_iff.mpr
    intro x hx t apart
    rw [hl.2] at hx
    rw [Triangular.cocycle,linkingPairing_aux_correct_mod] at apart
    have e : Triangular.pairing A x t = c x t :=
      (hb ⟨x,hx⟩ t apart).trans
        (DFunLike.congr_fun (DFunLike.congr_fun hc ⟨x,hx⟩) t).symm
    rw [linkingPairing_aux_correct,eD,e,← Matrix.toLinearMap₂'_apply']
    unfold Z
    rw [Matrix.toLinearMap₂'_toMatrix']
    exact add_neg_cancel _

end PairingCorrection

section CrossRank

variable {r k s : ℕ} {A : Matrix (Fin r) E ℤ} {x : Fin k → E → ZMod 2}
  {t : Fin k → Fin r → ZMod 2}

private def linkingPairing_aux_rect (A : Matrix (Fin r) E ℤ) (x : Fin k → E → ZMod 2)
    (t : Fin k → Fin r → ZMod 2) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j ↦ Triangular.pairing A (x i) (t j)

private theorem linkingPairing_aux_nonsingular (h : Triangular.FullList A x t) :
    LinearIndependent (ZMod 2) (linkingPairing_aux_rect A x t).row := by
  have ht : (linkingPairing_aux_rect A x t).IsLowerTriangular := fun i j hij ↦ h.upper i j hij
  exact linearIndependent_rows_of_det_ne_zero (ht.det_ne_zero_iff.mpr h.diagonal)

private theorem linkingPairing_aux_mix (A : Matrix (Fin r) E ℤ) (x : Fin k → E → ZMod 2)
    (t : Fin k → Fin r → ZMod 2) (u : Fin k → ZMod 2) (i : Fin k)
    (hi : LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row)
    (hx : x i ∈ Binary.dual (Binary.rowSpace A))
    (hd : ∀ j, Triangular.Apart (x i) (Triangular.cocycle A (t j))) :
    Triangular.pairing A (x i) (u ᵥ* Matrix.of t) = (linkingPairing_aux_rect A x t *ᵥ u) i := by
  have e := bilinearityOnRectangles _ _ (linkingPairing_aux_local hi).1
    (fun _ : Fin 1 ↦ x i) (fun j ↦ linkingPairing_aux_cc A (t j)) (fun _ ↦ hx)
    (fun j ↦ linkingPairing_aux_cocycle_mem A (t j))
    (fun _ j ↦ Set.disjoint_left.mpr (fun a ha h' ↦ h' (hd j a ha))) (fun _ ↦ 1) u
  have sum : ∑ j, u j • linkingPairing_aux_cc A (t j) = linkingPairing_aux_cc A (u ᵥ* Matrix.of t) := by
    rw [linkingPairing_aux_cc,vecMul_vecMul,vecMul_eq_sum]
    rfl
  simp only [Fin.sum_univ_one, one_smul,one_mul,sum,← linkingPairing_aux_eq_local hi hx] at e
  change linkingPairing_aux_lk A (x i) (u ᵥ* Matrix.of t) = _
  rw [e]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [Fintype E] in
private theorem linkingPairing_aux_mix_zero (A : Matrix (Fin r) E ℤ)
    (t : Fin k → Fin r → ZMod 2) (u : Fin k → ZMod 2) (e : E)
    (h : ∀ i, Triangular.cocycle A (t i) e = 0) :
    Triangular.cocycle A (u ᵥ* Matrix.of t) e = 0 := by
  rw [Triangular.cocycle,vecMul_vecMul]
  have hz : (Matrix.of t * A.map (Int.castRingHom (ZMod 2))).col e = 0 := funext h
  exact (congrArg (dotProduct u) hz).trans (dotProduct_zero _)

/-- Independent rows of a pairing rectangle can be tested against a dual
family of parameters without enlarging the union of cocycle supports. -/
private theorem linkingPairing_aux_rank (li : LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row)
    (hx : ∀ i, x i ∈ Binary.dual (Binary.rowSpace A))
    (hd : ∀ i j, Triangular.Apart (x i) (Triangular.cocycle A (t j))) :
    (linkingPairing_aux_rect A x t).rank ≤ Triangular.fullLength A := by
  let M := linkingPairing_aux_rect A x t
  obtain ⟨I,f,hf,span,ind⟩ := exists_linearIndependent' (ZMod 2) M.row
  let _ := Fintype.ofInjective f hf
  let e := (Fintype.equivFin I).symm
  let N := M.submatrix (f ∘ e) id
  have hi : LinearIndependent (ZMod 2) N.row := ind.comp e e.injective
  have rank : M.rank = Fintype.card I := by
    rw [← Fintype.card_fin (Fintype.card I),← hi.rank_matrix,
      M.rank_eq_finrank_span_row,N.rank_eq_finrank_span_row]
    have eq : Submodule.span (ZMod 2) (Set.range N.row) = Submodule.span (ZMod 2) (Set.range M.row) := by
      change Submodule.span (ZMod 2) (Set.range ((M.row ∘ f) ∘ e)) = _
      rw [e.surjective.range_comp,span]
    rw [eq]
  choose u hu using fun j : Fin (Fintype.card I) ↦ hi.mulVec_surjective (Pi.single j 1)
  let X := fun i ↦ x (f (e i))
  let T := fun j ↦ u j ᵥ* Matrix.of t
  have entry (i j) : Triangular.pairing A (X i) (T j) = (Pi.single j 1 : Fin (Fintype.card I) → ZMod 2) i := by
    rw [show X i = x (f (e i)) from rfl,show T j = u j ᵥ* Matrix.of t from rfl,
      linkingPairing_aux_mix A x t _ _ li (hx _) (hd _)]
    exact congrFun (hu j) i
  have apart (i j) : Triangular.Apart (X i) (Triangular.cocycle A (T j)) :=
    fun a ha ↦ linkingPairing_aux_mix_zero A t _ a (fun l ↦ hd _ l a ha)
  have L : Triangular.FullList A X T :=
    ⟨⟨fun i ↦ hx _,fun i j _ ↦ apart i j,fun i ↦ by simp [entry],
      fun i j h ↦ by simp [entry,h.ne]⟩,apart⟩
  exact rank.trans_le L.le_fullLength

private theorem linkingPairing_aux_rank_add (A B : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  have inc : LinearMap.range (A+B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    rw [mulVecLin_apply,add_mulVec]
    exact Submodule.add_mem_sup ⟨v,rfl⟩ ⟨v,rfl⟩
  exact (Submodule.finrank_mono inc).trans ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq _ _).le)

end CrossRank

section PairingSum

variable {X : Type} [Fintype X] {r s : ℕ}

private def linkingPairing_aux_block (A : Matrix (Fin r) E ℤ) (B : Matrix (Fin s) X ℤ) :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm id

private def linkingPairing_aux_left (t : Fin (r+s) → ZMod 2) (i : Fin r) := t (finSumFinEquiv (.inl i))

private def linkingPairing_aux_right (t : Fin (r+s) → ZMod 2) (i : Fin s) := t (finSumFinEquiv (.inr i))

omit [Fintype E] [Fintype X] in
private theorem linkingPairing_aux_words (A : Matrix (Fin r) E ℤ) (B : Matrix (Fin s) X ℤ)
    (t : Fin (r+s) → ZMod 2) :
    Triangular.cocycle (linkingPairing_aux_block A B) t =
    Sum.elim (Triangular.cocycle A (linkingPairing_aux_left t)) (Triangular.cocycle B (linkingPairing_aux_right t)) := by
  funext j
  rw [Triangular.cocycle,vecMul,dotProduct,
    ← (finSumFinEquiv (m := r) (n := s)).sum_comp, Fintype.sum_sum_type]
  cases j <;> simp [linkingPairing_aux_block,linkingPairing_aux_left,linkingPairing_aux_right,Triangular.cocycle,vecMul,dotProduct]

private theorem linkingPairing_aux_pair_sum (A : Matrix (Fin r) E ℤ) (B : Matrix (Fin s) X ℤ)
    (x : E ⊕ X → ZMod 2) (t : Fin (r+s) → ZMod 2) :
    Triangular.pairing (linkingPairing_aux_block A B) x t =
      Triangular.pairing A (x ∘ Sum.inl) (linkingPairing_aux_left t) +
      Triangular.pairing B (x ∘ Sum.inr) (linkingPairing_aux_right t) := by
  rw [Triangular.pairing,dotProduct,← (finSumFinEquiv (m := r) (n := s)).sum_comp,
    Fintype.sum_sum_type]
  simp [linkingPairing_aux_block,linkingPairing_aux_left,linkingPairing_aux_right,Triangular.pairing,Triangular.halfCycle,
    mulVec,dotProduct,Fintype.sum_sum_type,Triangular.digits]

private theorem linkingPairing_aux_subadd (U : BinarySpace E) (V : BinarySpace X) :
    Triangular.sigma (directSum U V) ≤ Triangular.sigma U + Triangular.sigma V := by
  obtain ⟨r,A,ha,ea⟩ := Triangular.exists_optimal_full U
  obtain ⟨s,B,hb,eb⟩ := Triangular.exists_optimal_full V
  let C := linkingPairing_aux_block A B
  have span : Binary.rowSpace C = Binary.directSum (Binary.rowSpace A) (Binary.rowSpace B) :=
    Binary.rowSpace_blockDiagonal A B
  have lift : Triangular.Lifts C (Binary.directSum U V) := by
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_,by rw [span,ha.2,hb.2]⟩
    change _ = finrank (ZMod 2) (Binary.rowSpace C)
    rw [span,Binary.finrank_directSum]
    have a : finrank (ZMod 2) (Binary.rowSpace A) = Fintype.card (Fin r) :=
      finrank_span_eq_card ha.1
    have b : finrank (ZMod 2) (Binary.rowSpace B) = Fintype.card (Fin s) :=
      finrank_span_eq_card hb.1
    rw [a,b,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨x,t,L⟩ := Triangular.exists_longest_full C
  let l := fun i ↦ x i ∘ Sum.inl
  let q := fun i ↦ x i ∘ Sum.inr
  have left (i) : l i ∈ Binary.dual (Binary.rowSpace A) := by
    have h := L.cycle i
    rw [span] at h
    apply Binary.mem_dual.mpr
    intro v hv
    have h' := Binary.mem_dual.mp h (Sum.elim v 0)
      (Binary.mem_directSum.mpr ⟨hv,(Binary.rowSpace B).zero_mem⟩)
    simpa [dotProduct,Fintype.sum_sum_type,l] using h'
  have right (i) : q i ∈ Binary.dual (Binary.rowSpace B) := by
    have h := L.cycle i
    rw [span] at h
    apply Binary.mem_dual.mpr
    intro v hv
    have h' := Binary.mem_dual.mp h (Sum.elim 0 v)
      (Binary.mem_directSum.mpr ⟨(Binary.rowSpace A).zero_mem,hv⟩)
    simpa [dotProduct,Fintype.sum_sum_type,q] using h'
  have cross (i j) := L.cross i j
  simp only [C,linkingPairing_aux_words] at cross
  let M := linkingPairing_aux_rect A l (fun i ↦ linkingPairing_aux_left (t i))
  let N := linkingPairing_aux_rect B q (fun i ↦ linkingPairing_aux_right (t i))
  have hm : M.rank ≤ Triangular.fullLength A :=
    linkingPairing_aux_rank ha.1 left (fun i j a ↦ cross i j (.inl a))
  have hn : N.rank ≤ Triangular.fullLength B :=
    linkingPairing_aux_rank hb.1 right (fun i j a ↦ cross i j (.inr a))
  have eq : linkingPairing_aux_rect C x t = M + N := by
    ext i j
    exact linkingPairing_aux_pair_sum A B (x i) (t j)
  have rank := (linkingPairing_aux_nonsingular L).rank_matrix
  rw [eq,Fintype.card_fin] at rank
  exact lift.sigma_le.trans (rank.symm.trans_le ((linkingPairing_aux_rank_add M N).trans
    (Nat.add_le_add (hm.trans_eq ea) (hn.trans_eq eb))))

end PairingSum

section CrossAppend

open Triangular

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r k l : ℕ}
  {A : Matrix (Fin r) ι ℤ} {H : Matrix ι κ ℤ}
  {V : Submodule (ZMod 2) (κ → ZMod 2)} {C D : Set ι} {f : κ → ι}
  {x : Fin k → ι → ZMod 2} {t : Fin k → Fin r → ZMod 2}

/-- Choose parameters for a minor that annihilate an entire preceding list. -/
private def linkingPairing_aux_zero (A : Matrix (Fin r) ι ℤ) (C : Set ι) (f : κ → ι)
    (V : BinarySpace κ) (x : Fin k → ι → ZMod 2) : Prop :=
  ∀ y ∈ V, ∃ t, Pinned A C t ∧ Triangular.cocycle A t ∘ f = y ∧
    ∀ i, pairing A (x i) t = 0

private theorem linkingPairing_aux_many (h : CycleMap A C f V H)
    (hv : linkingPairing_aux_zero A C f V x) :
    ∃ (s : ℕ) (P : Matrix (Fin s) (Fin r) ℤ), Lifts (P * A * H) V ∧
      ∀ t : Fin s → ZMod 2, Pinned A C (t ᵥ* P.map (Int.castRingHom (ZMod 2))) ∧
        ∀ i, pairing A (x i) (t ᵥ* P.map (Int.castRingHom (ZMod 2))) = 0 := by
  obtain ⟨s, B, hB⟩ := exists_lift V
  let M := B.map (Int.castRingHom (ZMod 2))
  have hm (i : Fin s) : M.row i ∈ V := by
    rw [← hB.2]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose p hp he hq using fun i => hv _ (hm i)
  let P := Matrix.of fun i => digits (p i)
  have hP : P.map (Int.castRingHom (ZMod 2)) = Matrix.of p := by
    ext i j
    exact cast_digits _ _
  have hM : (P * A * H).map (Int.castRingHom (ZMod 2)) = M := by
    rw [Matrix.map_mul, Matrix.map_mul, hP]
    ext i j
    exact congrFun ((h.read _ (hp i)).trans (he i)) j
  refine ⟨s, P, ?_, ?_⟩
  · rw [Lifts, Binary.rowSpace, hM]
    exact hB
  · intro t
    rw [hP]
    constructor
    · intro e hC
      rw [Triangular.cocycle, vecMul_vecMul]
      have hz : ((Matrix.of p) * A.map (Int.castRingHom (ZMod 2))).col e = 0 :=
        funext fun i => hp i _ hC
      exact (congrArg (dotProduct t) hz).trans (dotProduct_zero _)
    · intro i
      let q := fun a ↦ (halfCycle A (x i) a : ZMod 2)
      have hz : Matrix.of p *ᵥ q = 0 := funext fun j ↦ hq j i
      change (t ᵥ* Matrix.of p) ⬝ᵥ q = 0
      rw [← dotProduct_mulVec, hz, dotProduct_zero]

private theorem linkingPairing_aux_later (h : Restriction A C f V) (hCD : C ⊆ D)
    (hv : linkingPairing_aux_zero A D f V x) :
    ∃ (k : ℕ) (X : Fin k → ι → ZMod 2) (T : Fin k → Fin r → ZMod 2),
      sigma V ≤ k ∧ FullList A X T ∧
      (∀ i e, e ∉ C → e ∉ Set.range f → X i e = 0) ∧
      (∀ i, Pinned A D (T i) ∧ ∀ j, pairing A (x j) (T i) = 0) := by
  obtain ⟨H, hH⟩ := h.exists_cycleMap
  have hD : CycleMap A D f V H :=
    ⟨fun e he => hH.support e (fun hc => he (hCD hc)),
      fun u hu => hH.read u (fun e he => hu e (hCD he)), hH.cycle⟩
  obtain ⟨s, P, hl, hp⟩ := linkingPairing_aux_many hD hv
  obtain ⟨x, t, hlist⟩ := exists_longest_full (P * A * H)
  let X := fun i => H.map (Int.castRingHom (ZMod 2)) *ᵥ x i
  let T := fun i => t i ᵥ* P.map (Int.castRingHom (ZMod 2))
  have hx (i) : x i ∈ dual V := by rw [← hl.2]; exact hlist.cycle i
  have ht (i j) :
      Triangular.Apart (X i) (Triangular.cocycle A (T j)) ∧ pairing A (X i) (T j) = pairing (P * A * H) (x i) (t j) :=
    hD.transfer hl (hx i) (hp (t j)).1 (hlist.cross i j)
  refine ⟨_, X, T, hl.sigma_le, ⟨?_, fun i j => (ht i j).1⟩, ?_, fun i => hp (t i)⟩
  · refine ⟨fun i => hH.cycle _ (hx i), fun i j _ => (ht i j).1, ?_, ?_⟩
    · intro i
      rw [(ht i i).2]
      exact hlist.diagonal i
    · intro i j hij
      rw [(ht i j).2]
      exact hlist.upper i j hij
  · intro i e he hn
    apply Finset.sum_eq_zero
    intro j _
    simp [hH.support e he j (fun hj => hn ⟨j, hj⟩)]

private theorem linkingPairing_aux_append {y : Fin l → ι → ZMod 2} {u : Fin l → Fin r → ZMod 2}
    (left : FullList A x t) (right : FullList A y u)
    (a : ∀ i j, Triangular.Apart (x i) (Triangular.cocycle A (u j)))
    (b : ∀ i j, Triangular.Apart (y i) (Triangular.cocycle A (t j)))
    (z : ∀ i j, pairing A (x i) (u j) = 0) : k + l ≤ fullLength A := by
  have cross : ∀ i j, Triangular.Apart (Fin.append x y i)
      (Triangular.cocycle A (Fin.append t u j)) := by
    intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact left.cross _ _
    · exact a _ _
    · exact b _ _
    · exact right.cross _ _
  apply FullList.le_fullLength (A := A) (x := Fin.append x y) (t := Fin.append t u)
  refine ⟨⟨?_,fun i j _ ↦ cross i j,?_,?_⟩,cross⟩
  · intro i
    cases i using Fin.addCases
    · rw [Fin.append_left]; exact left.cycle _
    · rw [Fin.append_right]; exact right.cycle _
  · intro i
    cases i using Fin.addCases
    · rw [Fin.append_left,Fin.append_left]; exact left.diagonal _
    · rw [Fin.append_right,Fin.append_right]; exact right.diagonal _
  · intro i j h
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact left.upper _ _ h
    · exact z _ _
    · simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at h
      omega
    · simp only [Fin.lt_def, Fin.val_natAdd] at h
      exact right.upper _ _ (by omega)

private theorem linkingPairing_aux_superadd {X : Type} [Fintype X] (U : BinarySpace E) (W : BinarySpace X) :
    sigma U + sigma W ≤ sigma (Binary.directSum U W) := by
  obtain ⟨r,A,h,he⟩ := exists_optimal_full (Binary.directSum U W)
  have h₁ := h.restriction_inl (Set.empty_subset _)
  have h₂ := h.restriction_inl (Set.Subset.refl _)
  obtain ⟨k,x,t,hk,L,hx,ht⟩ := h₁.lift_full_list (Set.empty_subset _) h₂.vanishing_zero
  let S : Set (E ⊕ X) := {e | ∃ i, x i e ≠ 0}
  have left : S ⊆ Set.range Sum.inl := by
    rintro e ⟨i,hi⟩
    exact Classical.byContradiction fun hn ↦ hi (hx i e (by simp) hn)
  have pin : linkingPairing_aux_zero A S Sum.inr W x := by
    intro v hv
    obtain ⟨u,hu,eq⟩ := (h.restriction_inr left _).mp hv
    obtain ⟨c,hc⟩ := (linkingPairing_aux_nonsingular L).mulVec_surjective
      (fun i ↦ pairing A (x i) u)
    let w := c ᵥ* Matrix.of t
    have word : Triangular.cocycle A (u-w) =
        Triangular.cocycle A u - Triangular.cocycle A w := sub_vecMul _ _ _
    refine ⟨u-w,?_,?_,?_⟩
    · rintro e ⟨i,hi⟩
      rw [word,Pi.sub_apply,hu e ⟨i,hi⟩,linkingPairing_aux_mix_zero A t c e (fun j ↦ L.cross i j e hi),
        sub_zero]
    · funext j
      rw [word,Function.comp_apply,Pi.sub_apply,
        linkingPairing_aux_mix_zero A t c _ (fun i ↦ (ht i).1 _ ⟨j,rfl⟩),sub_zero]
      exact congrFun eq j
    · intro i
      rw [pairing,sub_dotProduct,sub_eq_zero]
      exact ((linkingPairing_aux_mix A x t c i h.1 (L.cycle i) (L.cross i)).trans (congrFun hc i)).symm
  obtain ⟨l,y,u,hl,R,hy,hu⟩ := linkingPairing_aux_later (h.restriction_inr (Set.empty_subset _))
    (Set.empty_subset _) pin
  refine (Nat.add_le_add hk hl).trans ((linkingPairing_aux_append L R
    (fun i j e hne ↦ (hu j).1 e ⟨i,hne⟩) ?_ (fun i j ↦ (hu j).2 i)).trans_eq he)
  intro i j e hne
  apply (ht j).1
  exact Classical.byContradiction fun hn ↦ hne (hy i e (by simp) hn)

end CrossAppend

/-- Theorem 5.9 (Linking pairing). Triangular lists force divisibility on adapted
bases. Pairings restrict to minors by disjointness-preserving injections. In the
binary case bilinear extension characterizes regularity. Both invariants are minor
monotone, detect regularity and give the stated direct-sum bounds. -/
theorem linkingPairing :
    (∀ (p : ℕ) [Fact p.Prime] {n : ℕ} (V : Submodule (ZMod p) (E → ZMod p))
      (A : Matrix E (Fin n) ℤ), Lift p A V →
      (∀ {k : ℕ} (x : Fin k → E → ZMod p) (t : Fin k → Fin n → ZMod p), TriangularList A x t →
        k ≤ maxExponent p A ∧ ∀ J, AdaptedRowBasis A x J → (p : ℤ) ^ k ∣ (A.submatrix J id).det) ∧
      ∀ {X : Type} [Fintype X] (W : Submodule (ZMod p) (X → ZMod p)), CoordinateMinor V W →
        ∃ (r : ℕ) (B : Matrix X (Fin r) ℤ), Lift p B W ∧ RestrictsPairing V A W B) ∧
    (∀ {n : ℕ} (V : BinarySpace E) (A : Matrix E (Fin n) ℤ), Lift 2 A V →
      (Regular V ↔ BilinearOnDisjoint V A)) ∧
    (∀ V : BinarySpace E, triCross V ≤ tri V ∧
      (∀ {X : Type} [Fintype X] (W : BinarySpace X), CoordinateMinor V W →
        triCross W ≤ triCross V ∧ tri W ≤ tri V) ∧
      (triCross V = 0 ↔ Regular V) ∧ (tri V = 0 ↔ Regular V) ∧
      ∀ {X : Type} [Fintype X] (W : BinarySpace X),
        triCross (directSum V W) = triCross V + triCross W) ∧
    (∀ {m : ℕ} {X : Fin m → Type} [∀ i, Fintype (X i)] (V : ∀ i, BinarySpace (X i)),
      (∀ i, ¬ Regular (V i)) → m ≤ tri (familySum V)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p _ n V A h
    refine ⟨fun x t L ↦ ⟨linkingPairing_aux_length h L,fun J hJ ↦ linkingPairing_aux_divides L hJ⟩,?_⟩
    intro X _ W minor
    exact linkingPairing_aux_restrict (A := Aᵀ) (U := V) h minor
  · intro n V A h
    exact linkingPairing_aux_bilinear (A := Aᵀ) (V := V) h
  · intro V
    simp only [triCross,tri,cross_list_iff,list_iff]
    refine ⟨Triangular.sigma_le_tau V,?_, Triangular.sigma_eq_zero_iff,
      Triangular.tau_eq_zero_iff,?_⟩
    · rintro X _ W ⟨Y,f,rfl⟩
      exact ⟨(Triangular.sigma_copies_le _ f).trans (Triangular.sigma_sectionSpace_le V Yᶜ),
        (Triangular.tau_copies_le _ f).trans (Triangular.tau_sectionSpace_le V Yᶜ)⟩
    · intro X _ W
      exact le_antisymm (linkingPairing_aux_subadd V W) (linkingPairing_aux_superadd V W)
  · intro m X _ V h
    simp only [tri,list_iff]
    exact (linkingPairing_aux_family V h).trans (Triangular.sigma_le_tau _)

end GroupOptimization.DeltaModularIP
end
