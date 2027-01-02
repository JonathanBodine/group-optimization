import GroupOptimization.DeltaModularIP.GraphicHostReduction.CircuitExports
import GroupOptimization.DeltaModularIP.GraphicHostReduction.CoordinatesAtASeparationHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open GraphicHost

section

open Shared.Schur

variable {m n p : ℕ}

theorem firstConfiguration_aux_reindex {I J L R : Type} [Fintype I] [Fintype J]
    [CommRing R] (A : Matrix L J R) (e : I ≃ J) (x : I → R) :
    A *ᵥ (x ∘ e.symm) = A.submatrix id e *ᵥ x := by
  ext i
  unfold mulVec dotProduct
  rw [← Equiv.sum_comp e]
  simp

theorem firstConfiguration_aux_transport {I J L : Type} [Fintype I] [Fintype J]
    (A : Matrix L J ℤ) (e : I ≃ J) {x : I → ℤ}
    (h : Circuit (kernel (A.submatrix id e)) x) :
    Circuit (kernel A) (x ∘ e.symm) := by
  have back (y : J → ℚ) (hy : y ∈ kernel A) : y ∘ e ∈ kernel (A.submatrix id e) := by
    change (overQ A).submatrix id e *ᵥ (y ∘ e) = 0
    rw [← firstConfiguration_aux_reindex,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    exact hy
  refine ⟨fun t ↦ h.1 (funext fun i ↦ by simpa using congrFun t (e i)),?_,?_,?_⟩
  · change overQ A *ᵥ ((fun i ↦ (x i : ℚ)) ∘ e.symm) = 0
    rw [firstConfiguration_aux_reindex]
    exact h.2.1
  · apply Nat.eq_one_of_dvd_one
    rw [← h.2.2.1]
    refine Finset.dvd_gcd fun i _ ↦ ?_
    simpa using (Finset.gcd_dvd (s := Finset.univ) (f := fun j ↦ ((x ∘ e.symm) j).natAbs)
      (Finset.mem_univ (e i)))
  intro y ne hy sub
  have yn : y ∘ e ≠ 0 := fun eq ↦ ne (funext fun j ↦ by simpa using congrFun eq (e.symm j))
  have small : Function.support (y ∘ e) ⊆ Function.support x := by
    intro i hi
    simpa [Function.mem_support] using sub (show e i ∈ Function.support y from hi)
  have eq := h.2.2.2 _ yn (back _ hy) small
  refine Set.Subset.antisymm sub fun j hj ↦ ?_
  have hmem : e.symm j ∈ Function.support (y ∘ e) := eq.symm ▸
    (show e.symm j ∈ Function.support x from hj)
  simpa [Function.mem_support] using hmem

theorem firstConfiguration_aux_rows {M : Matrix (Fin p) (Fin n) ℤ} (h : UnitColumns M) :
    LinearIndependent ℚ (overQ M).row := by
  obtain ⟨B,hB⟩ := h
  have eq : (overQ M).submatrix id B = 1 := by
    change overQ (M.submatrix id B) = _
    rw [hB,overQ,Matrix.map_one _ (map_zero _) (map_one _)]
  exact (BinaryMatroids.independent_iff_square (overQ M)ᵀ).mpr
    ⟨B,by rw [← transpose_submatrix,det_transpose,eq,det_one]; exact one_ne_zero⟩

theorem firstConfiguration_aux_residual
    (M : Matrix (Fin p) (Fin n) ℤ) (P : Matrix (Fin m) (Fin n) ℤ)
    (tu : TU M) (rows : LinearIndependent ℚ (overQ M).row)
    (B : Fin p → Fin n) (hb : ((overQ M).submatrix id B).det ≠ 0) (c : Fin n) :
    (residual (overQ M) (overQ P) B).col c = 0 ∨ ∃ z, Circuit (kernel M) z ∧
      (residual (overQ M) (overQ P) B).col c = fun i ↦ ((P *ᵥ z) i : ℚ) := by
  let A := overQ M
  let U := A.submatrix id B
  let T := (1 : Matrix (Fin n) (Fin n) ℚ).submatrix id B
  let v := U⁻¹ *ᵥ A.col c
  let x := Pi.single c (1 : ℚ) - T *ᵥ v
  have proj {r : ℕ} (N : Matrix (Fin r) (Fin n) ℚ) :
      N *ᵥ x = (residual A N B).col c := by
    change N *ᵥ (_ - _) = N.col c - (N.submatrix id B * U⁻¹ * A).col c
    rw [mulVec_sub,mulVec_single_one,mulVec_mulVec,show N * T = N.submatrix id B from
      mul_submatrix_one (Equiv.refl _) B N,col_mul_eq_mulVec_col,← mulVec_mulVec]
  have hu := isUnit_iff_ne_zero.mpr hb
  by_cases hc : c ∈ Set.range B
  · left
    obtain ⟨j,rfl⟩ := hc
    have hv : v = Pi.single j 1 := by
      change U⁻¹ *ᵥ U.col j = _
      rw [← col_mul_eq_mulVec_col,nonsing_inv_mul U hu,← mulVec_single_one,one_mulVec]
    rw [← proj,show x = 0 by unfold x; rw [hv,mulVec_single_one]; ext; simp [T,Pi.single_apply,Matrix.col,Matrix.one_apply,eq_comm],mulVec_zero]
  right
  obtain ⟨z,hz,_,_,_,unique,_⟩ := ((propertiesOfTUMatrices M).2.1 tu rows).1 B
    ((propertiesOfTUMatrices_aux_basis B).mp hb) |>.2.2 c hc
  have zero (i) (hi : i ∉ Set.range B) : (T *ᵥ v) i = 0 := by
    unfold mulVec dotProduct
    apply Finset.sum_eq_zero
    intro j _
    have neq : i ≠ B j := fun e ↦ hi ⟨j,e.symm⟩
    simp [T,neq]
  have ker : x ∈ kernel M := by
    change A *ᵥ (_ - _) = 0
    rw [mulVec_sub,mulVec_single_one,mulVec_mulVec,
      show A * T = U from mul_submatrix_one (Equiv.refl _) B A]
    unfold v
    rw [mulVec_mulVec,mul_nonsing_inv U hu,one_mulVec,sub_self]
  have hx := unique x ker (by simp [x,zero _ hc]) (by
    intro i hi
    by_contra hn
    simp only [Set.mem_insert_iff,not_or] at hn
    exact hi (by simp [x,hn.1,zero _ hn.2]))
  refine ⟨z,hz,?_⟩
  rw [← proj,hx]
  ext i
  simp [overQ,mulVec,dotProduct]

end

theorem absorption_aux_columns {b : Block} (K : Configuration b) (j : Fin K.s)
    (c : (K.site j).F) :
    let F := K.site j
    F.P.col c = 0 ∨ ∃ a ∈ F.T, F.P.col c = K.H.C.col a ∨ F.P.col c = -K.H.C.col a := by
  intro F
  let e := (F.F.orderIsoOfFin rfl).toEquiv
  let A := F.M.submatrix id e
  let P := F.P.submatrix id e
  let B := e.symm ∘ F.B
  have ha : A.submatrix id B = 1 := by
    ext i k
    change F.M i (e (e.symm (F.B k))) = _
    rw [Equiv.apply_symm_apply]
    exact congrFun (congrFun F.identity i) k
  have hb : (overQ A).submatrix id B = 1 := by
    change overQ (A.submatrix id B) = _
    rw [ha,overQ,Matrix.map_one _ (map_zero _) (map_one _)]
  have hp : (overQ P).submatrix id B = 0 := by
    ext i k
    have h : F.P i (F.B k) = 0 := congrFun (F.zeroOn k) i
    simp [P,B,overQ,h]
  have hr := firstConfiguration_aux_residual A P (F.tu.submatrix _ _)
    (firstConfiguration_aux_rows ⟨B,ha⟩) B (by rw [hb,det_one]; exact one_ne_zero) (e.symm c)
  simp only [Shared.Schur.residual,hp,Matrix.zero_mul,sub_zero] at hr
  have eq : (overQ P).col (e.symm c) = (overQ F.P).col c := by ext; simp [P,overQ,Matrix.col]
  rw [eq] at hr
  rcases hr with hz|⟨z,hz,eq⟩
  · exact Or.inl (funext fun i ↦ Int.cast_eq_zero.mp
      (show (F.P i c : ℚ) = 0 from congrFun hz i))
  have he : F.P.col c = F.P *ᵥ (z ∘ e.symm) := by
    rw [firstConfiguration_aux_reindex]
    exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun eq i)
  rw [he]
  exact circuitExports K j _ (firstConfiguration_aux_transport F.M e hz)

theorem absorption_aux_ternary {b : Block} (K : Configuration b) :
    K.Ternary := by
  refine ⟨K.H.tu.apply,fun j ↦ ⟨(K.site j).tu.apply,?_⟩⟩
  intro i f
  change (K.site j).P.col f i ∈ _
  rcases absorption_aux_columns K j f with h|⟨a,_,h|h⟩
  · rw [h]
    exact ⟨0,rfl⟩
  · rw [h]
    exact K.H.tu.apply i a
  rw [h,Pi.neg_apply,Polyhedra.sign_iff_abs_le,abs_neg]
  exact (Polyhedra.sign_iff_abs_le _).mp (K.H.tu.apply i a)

section

open findingSeparation_aux_search Shared.Schur

variable (b : Block)

def firstConfiguration_aux_V :=
  Finset.univ.filter fun u ↦ ((b.S.Λ b.i).sign u).isSome

def firstConfiguration_aux_v (i : Fin b.m) :=
  ((firstConfiguration_aux_V b).orderIsoOfFin rfl i).val

def firstConfiguration_aux_ε (i : Fin b.m) :=
  ((b.S.Λ b.i).sign (firstConfiguration_aux_v b i)).get
    (Finset.mem_filter.mp (((firstConfiguration_aux_V b).orderIsoOfFin rfl i).property)).2

private def firstConfiguration_aux_U : Matrix (Fin b.m) (Fin b.S.v) ℤ :=
  Matrix.of fun i ↦ signedUnit (firstConfiguration_aux_v b i) (firstConfiguration_aux_ε b i)

private theorem firstConfiguration_aux_pick (i : Fin b.m) :
    firstConfiguration_aux_U b *ᵥ firstConfiguration_aux_U b i = Pi.single i 1 := by
  have inj : Function.Injective (firstConfiguration_aux_v b) :=
    Subtype.val_injective.comp ((firstConfiguration_aux_V b).orderIsoOfFin rfl).injective
  ext j
  have sq : (firstConfiguration_aux_ε b i : ℤ) * (firstConfiguration_aux_ε b i : ℤ) = 1 := by
    rcases Int.isUnit_iff.mp (firstConfiguration_aux_ε b i).isUnit with h|h <;> simp [h]
  by_cases e : j = i
  · subst j
    simp [firstConfiguration_aux_U,signedUnit,mulVec,dotProduct,ite_mul,sq]
  · simp [firstConfiguration_aux_U,signedUnit,mulVec,dotProduct,ite_mul,inj.eq_iff,e,Ne.symm e]

private theorem firstConfiguration_aux_get {x} (hx : x ∈ (b.S.Λ b.i).entries) :
    ∃ i, x = firstConfiguration_aux_U b i := by
  rcases hx with ⟨h,_⟩|⟨v,ε,h,rfl⟩
  · simp [b.ungrounded] at h
  have hv : v ∈ firstConfiguration_aux_V b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [h]⟩
  let i : Fin b.m := ((firstConfiguration_aux_V b).orderIsoOfFin rfl).symm ⟨v,hv⟩
  have hi : firstConfiguration_aux_v b i = v := congrArg Subtype.val
    (((firstConfiguration_aux_V b).orderIsoOfFin rfl).apply_symm_apply _)
  have εi : firstConfiguration_aux_ε b i = ε := by
    apply Option.some.inj
    unfold firstConfiguration_aux_ε
    exact (Option.some_get _).trans (show (b.S.Λ b.i).sign (firstConfiguration_aux_v b i) = some ε by rw [hi,h])
  refine ⟨i,?_⟩
  change signedUnit v ε = signedUnit (firstConfiguration_aux_v b i) (firstConfiguration_aux_ε b i)
  rw [hi,εi]

private theorem firstConfiguration_aux_tu : TU b.M :=
  (b.diagonal.1 b.i).2.submatrix id ((b.S.part b.i).orderIsoOfFin rfl)

abbrev firstConfiguration_aux_F := frame b.M ∅

def firstConfiguration_aux_A := table b.M ∅

private def firstConfiguration_aux_R :=
  b.P - b.P.submatrix id (firstConfiguration_aux_F b).I * firstConfiguration_aux_A b

def firstConfiguration_aux_Xi := firstConfiguration_aux_U b * firstConfiguration_aux_R b

theorem firstConfiguration_aux_Ainfo :
    TU (firstConfiguration_aux_A b) ∧
    (firstConfiguration_aux_A b).submatrix id (firstConfiguration_aux_F b).I = 1 ∧
    kernel (firstConfiguration_aux_A b) = kernel b.M := by
  have ht := firstConfiguration_aux_tu b
  refine ⟨Pivots.representingSeparation_aux_tu _ ht,Pivots.representingSeparation_aux_picked _ ht,?_⟩
  ext x
  exact (Pivots.representingSeparation_aux_kernel (firstConfiguration_aux_F b) ℚ ht x).symm

private theorem firstConfiguration_aux_Rcircuit (z : Fin b.size → ℤ)
    (hz : Circuit (kernel (firstConfiguration_aux_A b)) z) :
    firstConfiguration_aux_R b *ᵥ z = 0 ∨
      ∃ i j, firstConfiguration_aux_R b *ᵥ z =
        firstConfiguration_aux_U b i - firstConfiguration_aux_U b j := by
  have h : firstConfiguration_aux_A b *ᵥ z = 0 := by
    ext i
    have hi : (overQ (firstConfiguration_aux_A b) *ᵥ (fun j ↦ (z j : ℚ))) i = 0 := congrFun hz.2.1 i
    apply Int.cast_injective (α := ℚ)
    simpa [overQ,mulVec,dotProduct,Matrix.map] using! hi
  rw [firstConfiguration_aux_R,sub_mulVec,← mulVec_mulVec,h,mulVec_zero,sub_zero]
  rw [(firstConfiguration_aux_Ainfo b).2.2] at hz
  let e := ((b.S.part b.i).orderIsoOfFin rfl).toEquiv
  have t := b.terminals b.i _ (firstConfiguration_aux_transport (b.S.block b.i) e hz)
  rw [firstConfiguration_aux_reindex] at t
  rcases t with t|⟨x,hx,y,hy,h⟩
  · exact Or.inl t
  obtain ⟨i,rfl⟩ := firstConfiguration_aux_get b hx
  obtain ⟨j,rfl⟩ := firstConfiguration_aux_get b hy
  exact Or.inr ⟨i,j,h⟩

private theorem firstConfiguration_aux_XiCircuit (z : Fin b.size → ℤ)
    (hz : Circuit (kernel (firstConfiguration_aux_A b)) z) :
    ∃ i j, firstConfiguration_aux_Xi b *ᵥ z = Pi.single i 1 - Pi.single j 1 := by
  rw [firstConfiguration_aux_Xi,← mulVec_mulVec]
  rcases firstConfiguration_aux_Rcircuit b z hz with h|⟨i,j,h⟩
  · let i : Fin b.m := ⟨0,lt_of_lt_of_le (by decide : 0 < 4) b.many⟩
    exact ⟨i,i,by rw [h,mulVec_zero,sub_self]⟩
  exact ⟨i,j,by rw [h,mulVec_sub,firstConfiguration_aux_pick,firstConfiguration_aux_pick]⟩

private theorem firstConfiguration_aux_Rcols (c : Fin b.size) :
    (firstConfiguration_aux_R b).col c = 0 ∨ ∃ i j, (firstConfiguration_aux_R b).col c =
      firstConfiguration_aux_U b i - firstConfiguration_aux_U b j := by
  let A := firstConfiguration_aux_A b
  let B := (firstConfiguration_aux_F b).I
  have ha := firstConfiguration_aux_Ainfo b
  have iden : (overQ A).submatrix id B = 1 := by
    change overQ (A.submatrix id B) = _
    rw [show A.submatrix id B = 1 from ha.2.1]
    exact Matrix.map_one _ (map_zero (Int.castRingHom ℚ)) (map_one (Int.castRingHom ℚ))
  have t := firstConfiguration_aux_residual A b.P ha.1 (firstConfiguration_aux_rows ⟨B,ha.2.1⟩)
    B (by rw [iden,det_one]; exact one_ne_zero) c
  have eq : residual (overQ A) (overQ b.P) B = overQ (firstConfiguration_aux_R b) := by
    rw [Shared.Schur.residual,iden,inv_one,Matrix.mul_one,firstConfiguration_aux_R]
    unfold overQ
    rw [Matrix.map_sub _ (map_sub _)]
    have ht : overQ (b.P.submatrix id B * A) = overQ (b.P.submatrix id B) * overQ A := Matrix.map_mul
    exact congrArg (fun T ↦ b.P.map (Int.castRingHom ℚ) - T) ht.symm
  rw [eq] at t
  rcases t with t|⟨z,hz,he⟩
  · exact Or.inl (funext fun i ↦ Int.cast_eq_zero.mp (show ((firstConfiguration_aux_R b) i c : ℚ) = 0 from congrFun t i))
  have h : (firstConfiguration_aux_R b).col c = b.P *ᵥ z :=
    funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun he i)
  have ker : A *ᵥ z = 0 := by
    ext i
    apply Int.cast_injective (α := ℚ)
    have hi : (overQ A *ᵥ (fun j ↦ (z j : ℚ))) i = 0 := congrFun hz.2.1 i
    simpa [overQ,mulVec,dotProduct,Matrix.map] using! hi
  have h' : firstConfiguration_aux_R b *ᵥ z = b.P *ᵥ z := by
    rw [firstConfiguration_aux_R,sub_mulVec,← mulVec_mulVec,ker,mulVec_zero,sub_zero]
  rw [h,← h']
  exact firstConfiguration_aux_Rcircuit b z hz

private theorem firstConfiguration_aux_trace :
    (firstConfiguration_aux_U b)ᵀ * firstConfiguration_aux_Xi b = firstConfiguration_aux_R b ∧
      ∀ c, ∑ j, firstConfiguration_aux_Xi b j c = 0 := by
  have col (c) : ((firstConfiguration_aux_U b)ᵀ * firstConfiguration_aux_Xi b).col c =
        (firstConfiguration_aux_R b).col c ∧
      ∑ j, (firstConfiguration_aux_Xi b).col c j = 0 := by
    rw [firstConfiguration_aux_Xi,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col]
    rcases firstConfiguration_aux_Rcols b c with h|⟨i,j,h⟩
    · simp [h]
    rw [h,mulVec_sub,firstConfiguration_aux_pick,firstConfiguration_aux_pick,
      mulVec_sub,mulVec_single_one,mulVec_single_one]
    refine ⟨rfl,?_⟩
    simp [Finset.sum_sub_distrib,Pi.single_apply]
  exact ⟨Matrix.ext fun i j ↦ congrFun (col j).1 i,fun c ↦ (col c).2⟩

theorem firstConfiguration_aux_traces (x : Fin b.size → ℚ) :
    overQ (firstConfiguration_aux_Xi b) *ᵥ x ∈ zeroSum b.m := by
  rw [coordinatesAtASeparation_aux_expand]
  refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
  change ∑ i, (firstConfiguration_aux_Xi b i c : ℚ) = 0
  exact_mod_cast (firstConfiguration_aux_trace b).2 c

theorem firstConfiguration_aux_relation (x : Fin b.size → ℚ) (ξ : zeroSum b.m) :
    (x,ξ) ∈ b.allowedPairs ↔
      overQ (firstConfiguration_aux_A b) *ᵥ x = 0 ∧ overQ (firstConfiguration_aux_Xi b) *ᵥ x = ξ.val := by
  let U := firstConfiguration_aux_U b
  have proj : overQ U * overQ Uᵀ = 1 := by
    have e : U * Uᵀ = 1 := by
      ext i j
      change (U * Uᵀ).col j i = _
      rw [col_mul_eq_mulVec_col,show Uᵀ.col j = firstConfiguration_aux_U b j from rfl]
      change (firstConfiguration_aux_U b *ᵥ _) i = _
      rw [firstConfiguration_aux_pick]
      simp [Pi.single_apply,Matrix.one_apply]
    rw [overQ,overQ,← Matrix.map_mul,e,Matrix.map_one _ (map_zero _) (map_one _)]
  change (x ∈ kernel b.M ∧ _) ↔ (x ∈ kernel (firstConfiguration_aux_A b) ∧ _)
  rw [(firstConfiguration_aux_Ainfo b).2.2]
  refine and_congr_right fun hx ↦ ?_
  rw [← (firstConfiguration_aux_Ainfo b).2.2] at hx
  have he : overQ b.P *ᵥ x =
      overQ Uᵀ *ᵥ overQ (firstConfiguration_aux_Xi b) *ᵥ x := by
    rw [mulVec_mulVec,overQ,overQ,overQ,← Matrix.map_mul,
      show Uᵀ * firstConfiguration_aux_Xi b = _ from (firstConfiguration_aux_trace b).1,
      firstConfiguration_aux_R,Matrix.map_sub _ (map_sub _),Matrix.map_mul,
      sub_mulVec,← mulVec_mulVec,show (firstConfiguration_aux_A b).map (Int.castRingHom ℚ) *ᵥ x = 0 from hx,
      mulVec_zero,sub_zero]
  change overQ b.P *ᵥ x = ∑ j, ξ.val j • b.terminal j ↔ _
  have term : (∑ j, ξ.val j • b.terminal j) = overQ Uᵀ *ᵥ ξ.val :=
    (coordinatesAtASeparation_aux_expand _ _).symm
  rw [he,term]
  constructor
  · intro e
    have t := congrArg (fun y ↦ overQ U *ᵥ y) e
    simpa only [mulVec_mulVec,← Matrix.mul_assoc,proj,one_mulVec,Matrix.one_mul] using t
  exact fun h ↦ congrArg _ h

private abbrev firstConfiguration_aux_r := b.m - 1

private abbrev firstConfiguration_aux_q := (overQ b.M).rank

private def firstConfiguration_aux_shift : Fin (firstConfiguration_aux_r b + 1) ≃ Fin b.m :=
  finCongr (Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 4) b.many))

/-- Use the first terminal for the omitted coordinate. The sum-zero condition
recovers it from the other m − 1 entries. -/
private def firstConfiguration_aux_up (i : Fin (firstConfiguration_aux_r b)) :=
  firstConfiguration_aux_shift b i.succ

private def firstConfiguration_aux_Y :=
  (firstConfiguration_aux_Xi b).submatrix (firstConfiguration_aux_up b) id

private def firstConfiguration_aux_diff (i j : Fin b.m) (k : Fin (firstConfiguration_aux_r b)) : ℤ :=
  (if i = firstConfiguration_aux_up b k then 1 else 0) -
  (if j = firstConfiguration_aux_up b k then 1 else 0)

private def firstConfiguration_aux_anchors :=
  Matrix.of fun k (s : Fin (b.m * b.m)) ↦
    firstConfiguration_aux_diff b (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2 k

private theorem firstConfiguration_aux_inc (i j : Fin b.m) :
    IncidenceColumn (firstConfiguration_aux_diff b i j) := by
  let e := firstConfiguration_aux_shift b
  refine ⟨e.symm i,e.symm j,fun k ↦ ?_⟩
  simp only [firstConfiguration_aux_diff,firstConfiguration_aux_up,e,Equiv.symm_apply_eq]
  rfl

private theorem firstConfiguration_aux_ternary
    (I : Fin (firstConfiguration_aux_q b) → Fin b.size)
    (hi : ((overQ (firstConfiguration_aux_A b)).submatrix id I).det ≠ 0) (c : Fin b.size) :
    ∃ z : Fin (firstConfiguration_aux_r b) → ℤ, IncidenceColumn z ∧
      (Shared.Schur.residual (overQ (firstConfiguration_aux_A b)) (overQ (firstConfiguration_aux_Y b)) I).col c =
        fun k ↦ (z k : ℚ) := by
  have a := firstConfiguration_aux_Ainfo b
  rcases firstConfiguration_aux_residual (firstConfiguration_aux_A b) (firstConfiguration_aux_Y b)
    a.1 (firstConfiguration_aux_rows ⟨_,a.2.1⟩) I hi c with h|⟨z,hz,h⟩
  · exact ⟨0,⟨0,0,by simp⟩,by rw [h]; simp; rfl⟩
  obtain ⟨i,j,eq⟩ := firstConfiguration_aux_XiCircuit b z hz
  refine ⟨_,firstConfiguration_aux_inc b i j,h.trans ?_⟩
  ext k
  change ((firstConfiguration_aux_Xi b *ᵥ z) (firstConfiguration_aux_up b k) : ℚ) = _
  rw [eq]
  simp [Pi.single_apply,firstConfiguration_aux_diff,eq_comm]

private def firstConfiguration_aux_stack :=
  fromBlocks (firstConfiguration_aux_A b) 0 (firstConfiguration_aux_Y b)
    (firstConfiguration_aux_anchors b)

private theorem firstConfiguration_aux_zero :
    (firstConfiguration_aux_Y b).submatrix id (firstConfiguration_aux_F b).I = 0 := by
  have hr : (firstConfiguration_aux_R b).submatrix id (firstConfiguration_aux_F b).I = 0 := by
    rw [firstConfiguration_aux_R,submatrix_sub]
    change b.P.submatrix id _ - (_ * firstConfiguration_aux_A b).submatrix id _ = _
    erw [submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id,(firstConfiguration_aux_Ainfo b).2.1,Matrix.mul_one,sub_self]
  have hx : (firstConfiguration_aux_Xi b).submatrix id (firstConfiguration_aux_F b).I = 0 := by
    rw [firstConfiguration_aux_Xi,submatrix_mul _ _ _ id _ Function.bijective_id,hr,Matrix.mul_zero]
  ext i j
  exact congrFun (congrFun hx (firstConfiguration_aux_up b i)) j

private def firstConfiguration_aux_units :=
  Sum.map (firstConfiguration_aux_F b).I (fun i ↦ finProdFinEquiv
    (firstConfiguration_aux_up b i,firstConfiguration_aux_shift b 0))

private theorem firstConfiguration_aux_unit :
    (firstConfiguration_aux_stack b).submatrix id (firstConfiguration_aux_units b) = 1 := by
  ext (i|i) (j|j)
  · change ((firstConfiguration_aux_A b).submatrix id (firstConfiguration_aux_F b).I) i j = _
    rw [(firstConfiguration_aux_Ainfo b).2.1]
    simp [Matrix.one_apply]
  · simp [firstConfiguration_aux_units,firstConfiguration_aux_stack]
  · change ((firstConfiguration_aux_Y b).submatrix id (firstConfiguration_aux_F b).I) i j = _
    rw [firstConfiguration_aux_zero]
    simp
  · change firstConfiguration_aux_diff b (finProdFinEquiv.symm (finProdFinEquiv
        (firstConfiguration_aux_up b j,firstConfiguration_aux_shift b 0))).1
      (finProdFinEquiv.symm (finProdFinEquiv
        (firstConfiguration_aux_up b j,firstConfiguration_aux_shift b 0))).2 i = _
    rw [Equiv.symm_apply_apply]
    simp [firstConfiguration_aux_diff,firstConfiguration_aux_up,Matrix.one_apply,eq_comm]

private theorem firstConfiguration_aux_stackTU : TU (firstConfiguration_aux_stack b) := by
  let A := overQ (firstConfiguration_aux_A b)
  let B := overQ (firstConfiguration_aux_Y b)
  let C := overQ (firstConfiguration_aux_anchors b)
  have unit : UnitColumns (overQ (firstConfiguration_aux_stack b)) := by
    refine ⟨firstConfiguration_aux_units b,?_⟩
    change overQ ((firstConfiguration_aux_stack b).submatrix id (firstConfiguration_aux_units b)) = _
    rw [firstConfiguration_aux_unit]
    exact Matrix.map_one _ (map_zero (Int.castRingHom ℚ)) (map_one (Int.castRingHom ℚ))
  have full : unitFull A := by
    intro I hi
    exact (privateBasesAndResiduals_aux_sign.mp
      ((isTotallyUnimodular_iff _).mp ((coordinatesAtASeparation_aux_castTU _).mp
        (firstConfiguration_aux_Ainfo b).1) _ id I)).resolve_left hi
  have ok (I) (hi : (A.submatrix id I).det ≠ 0)
      (f : Fin (firstConfiguration_aux_r b) → Fin b.size ⊕ Fin (b.m * b.m)) :
      ((fromCols (Shared.Schur.residual A B I) C).submatrix id f).det ∈ Set.range SignType.cast := by
    have rep (j) : ∃ z, IncidenceColumn z ∧ (fromCols (Shared.Schur.residual A B I) C).col (f j) =
        fun k ↦ (z k : ℚ) := by
      cases f j with
      | inl c => exact firstConfiguration_aux_ternary b I hi c
      | inr s => exact ⟨_,firstConfiguration_aux_inc b (finProdFinEquiv.symm s).1
          (finProdFinEquiv.symm s).2,rfl⟩
    choose z hz eq using rep
    let M := Matrix.of fun i j ↦ z j i
    have tu := (propertiesOfTUMatrices M).2.2.1 hz
    have t := (coordinatesAtASeparation_aux_castTU M).mp tu
    rw [show (fromCols (Shared.Schur.residual A B I) C).submatrix id f = overQ M from
      Matrix.ext fun i j ↦ congrFun (eq j) i]
    simpa using (isTotallyUnimodular_iff _).mp t _ id id
  have eq : overQ (firstConfiguration_aux_stack b) = fromBlocks A 0 B C := by
    ext (i|i) (j|j) <;> rfl
  have htu := coordinatesAtASeparation_aux_full unit (fun f ↦ by
    rw [eq]
    exact coordinatesAtASeparation_aux_block A B C full ok f)
  intro k f g hf hg
  obtain ⟨s,hs⟩ := htu k f g hf hg
  change _ = (overQ ((firstConfiguration_aux_stack b).submatrix f g)).det at hs
  rw [propertiesOfTUMatrices_aux_det] at hs
  refine ⟨s,Int.cast_injective (α := ℚ) ?_⟩
  rw [← hs]
  cases s <;> simp

end

section

variable {d n : ℕ} (C : Matrix (Fin d) (Fin n) ℤ)

def firstConfiguration_aux_pm (a b : Fin d → ℤ) := a = b ∨ a = -b

def firstConfiguration_aux_eligible (j : Fin n) :=
  C.col j ≠ 0 ∧ ∀ i, C.col j ≠ -Pi.single i 1

def firstConfiguration_aux_keep :=
  Finset.univ.filter fun j ↦ firstConfiguration_aux_eligible C j ∧
    ∀ i, i < j → firstConfiguration_aux_eligible C i →
      ¬ firstConfiguration_aux_pm (C.col j) (C.col i)

def firstConfiguration_aux_rep :=
  C.submatrix id ((firstConfiguration_aux_keep C).orderEmbOfFin rfl)

theorem firstConfiguration_aux_kept (i : Fin (firstConfiguration_aux_keep C).card) :
    firstConfiguration_aux_eligible C ((firstConfiguration_aux_keep C).orderEmbOfFin rfl i) :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (firstConfiguration_aux_keep C) rfl i)).2.1

theorem firstConfiguration_aux_distinct {i j : Fin n}
    (hi : i ∈ firstConfiguration_aux_keep C) (hj : j ∈ firstConfiguration_aux_keep C)
    (eq : firstConfiguration_aux_pm (C.col i) (C.col j)) : i = j := by
  have a := (Finset.mem_filter.mp hi).2
  have b := (Finset.mem_filter.mp hj).2
  rcases lt_trichotomy i j with h|h|h
  · exact (b.2 i h a.1 (eq.imp Eq.symm (fun e ↦ by rw [e,neg_neg]))).elim
  · exact h
  exact (a.2 j h b.1 eq).elim

theorem firstConfiguration_aux_surj (unit : UnitColumns C)
    (i : Fin n) (hi : C.col i ≠ 0) :
    ∃ j, firstConfiguration_aux_pm (C.col i) ((firstConfiguration_aux_rep C).col j) := by
  let S := Finset.univ.filter fun j ↦ firstConfiguration_aux_eligible C j ∧
    firstConfiguration_aux_pm (C.col i) (C.col j)
  have ne : S.Nonempty := by
    by_cases h : ∀ k, C.col i ≠ -Pi.single k 1
    · exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hi,h⟩,.inl rfl⟩⟩
    push Not at h
    obtain ⟨k,hk⟩ := h
    obtain ⟨B,hB⟩ := unit
    have eq : C.col (B k) = Pi.single k 1 := by
      change (C.submatrix id B).col k = _
      rw [hB,← mulVec_single_one,one_mulVec]
    refine ⟨B k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨?_,?_⟩,.inr (by rw [eq,hk])⟩⟩
    · simp [eq]
    intro j he
    rw [eq] at he
    have := congrFun he k
    by_cases ej : k = j <;> simp [ej] at this
  let j := S.min' ne
  obtain ⟨hj,h⟩ := (Finset.mem_filter.mp (S.min'_mem ne)).2
  have keep : j ∈ firstConfiguration_aux_keep C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,?_⟩
    intro k lt hk eq
    apply lt.not_ge (S.min'_le k ?_)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,?_⟩
    change firstConfiguration_aux_pm (C.col i) (C.col j) at h
    rcases h with h|h <;> rcases eq with e|e <;> simp [firstConfiguration_aux_pm,h,e]
  have hit : j ∈ Set.range ((firstConfiguration_aux_keep C).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact keep
  obtain ⟨k,hk⟩ := hit
  exact ⟨k,show firstConfiguration_aux_pm (C.col i) (C.col _) by rw [hk]; exact h⟩

theorem firstConfiguration_aux_unital (unit : UnitColumns C) :
    UnitColumns (firstConfiguration_aux_rep C) := by
  obtain ⟨B,hB⟩ := unit
  have cols (i) : ∃ j, (firstConfiguration_aux_rep C).col j = Pi.single i 1 := by
    have e : C.col (B i) = Pi.single i 1 := by
      change (C.submatrix id B).col i = _
      rw [hB,← mulVec_single_one,one_mulVec]
    obtain ⟨j,h⟩ := firstConfiguration_aux_surj C ⟨B,hB⟩ (B i) (by simp [e])
    rw [e] at h
    exact ⟨j,(h.resolve_right (fun t ↦ (firstConfiguration_aux_kept C j).2 i
      (by rw [t,neg_neg]; rfl))).symm⟩
  choose J hJ using cols
  refine ⟨J,Matrix.ext fun i j ↦ ?_⟩
  change (firstConfiguration_aux_rep C).col (J j) i = _
  rw [hJ]
  simp [Pi.single_apply,Matrix.one_apply]

theorem firstConfiguration_aux_simple (tu : TU C) :
    Pairwise fun i j ↦ ¬Parallel ((overQ (firstConfiguration_aux_rep C)).col i)
      ((overQ (firstConfiguration_aux_rep C)).col j) := by
  let M := firstConfiguration_aux_rep C
  intro i j ne h
  have nz : M.col j ≠ 0 := (firstConfiguration_aux_kept C j).1
  obtain ⟨r,hr⟩ := Function.ne_iff.mp nz
  have mag (k) (h : M.col k r ≠ 0) : M.col k r = 1 ∨ M.col k r = -1 := by
    have ht : TU M := tu.submatrix _ _
    have := abs_le.mp ((Polyhedra.sign_iff_abs_le (M.col k r)).mp (ht.apply r k))
    omega
  change M.col j r ≠ 0 at hr
  obtain ⟨ni,_,a,ha⟩ := h
  have an : a ≠ 0 := fun e ↦ ni (ha.trans (by rw [e,zero_smul]))
  have he (s) : (M.col i s : ℚ) = a * M.col j s := congrFun ha s
  have ri : M.col i r ≠ 0 := by
    intro t
    have := he r
    rw [t,Int.cast_zero] at this
    exact mul_ne_zero an (Int.cast_ne_zero.mpr hr) this.symm
  have hu : a = 1 ∨ a = -1 := by
    have := he r
    rcases mag i ri with hi|hi <;> rcases mag j hr with hj|hj <;> rw [hi,hj] at this <;> norm_num at this <;>
      first | left; linarith | right; linarith
  have same : firstConfiguration_aux_pm (M.col i) (M.col j) := by
    rcases hu with rfl|rfl
    · exact Or.inl (funext fun s ↦ Int.cast_injective (α := ℚ) (by simpa using he s))
    exact Or.inr (funext fun s ↦ Int.cast_injective (α := ℚ) (by simpa using he s))
  exact ne (((firstConfiguration_aux_keep C).orderEmbOfFin rfl).injective
    (firstConfiguration_aux_distinct C (Finset.orderEmbOfFin_mem _ _ i)
      (Finset.orderEmbOfFin_mem _ _ j) same))

end

section

variable (b : Block)

abbrev firstConfiguration_aux_d := firstConfiguration_aux_q b + firstConfiguration_aux_r b

abbrev firstConfiguration_aux_n := b.size + b.m * b.m

def firstConfiguration_aux_C : Matrix (Fin (firstConfiguration_aux_d b))
    (Fin (firstConfiguration_aux_n b)) ℤ :=
  (firstConfiguration_aux_stack b).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem firstConfiguration_aux_Ctu : TU (firstConfiguration_aux_C b) :=
  (firstConfiguration_aux_stackTU b).submatrix _ _

private theorem firstConfiguration_aux_Cunit : UnitColumns (firstConfiguration_aux_C b) := by
  let f : Fin (firstConfiguration_aux_d b) → Fin (firstConfiguration_aux_n b) :=
    finSumFinEquiv ∘ firstConfiguration_aux_units b ∘ finSumFinEquiv.symm
  refine ⟨f,?_⟩
  ext i j
  change firstConfiguration_aux_stack b (finSumFinEquiv.symm i)
    (finSumFinEquiv.symm (finSumFinEquiv _)) = _
  rw [Equiv.symm_apply_apply]
  change ((firstConfiguration_aux_stack b).submatrix id (firstConfiguration_aux_units b))
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) = _
  rw [firstConfiguration_aux_unit]
  simp [Matrix.one_apply]

def firstConfiguration_aux_ω :
    zeroSum b.m →ₗ[ℚ] (Fin (firstConfiguration_aux_d b) → ℚ) where
  toFun ξ := Sum.elim 0 (ξ.val ∘ firstConfiguration_aux_up b) ∘ finSumFinEquiv.symm
  map_add' x y := by
    ext i
    obtain ⟨i|i,rfl⟩ := finSumFinEquiv.surjective i
    · simp
    · simp
  map_smul' r x := by
    ext i
    obtain ⟨i|i,rfl⟩ := finSumFinEquiv.surjective i
    · simp
    · simp

private theorem firstConfiguration_aux_injective :
    Function.Injective (firstConfiguration_aux_ω b) := by
  intro x y eq
  let e := firstConfiguration_aux_shift b
  have h (i) : x.val (e (Fin.succ i)) = y.val (e (Fin.succ i)) := by
    have a := congrFun eq (finSumFinEquiv (Sum.inr i))
    simpa only [firstConfiguration_aux_ω,LinearMap.coe_mk,AddHom.coe_mk,
      Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr] using! a
  have sum (z : zeroSum b.m) : z.val (e 0) + ∑ i, z.val (e (Fin.succ i)) = 0 := by
    rw [← Fin.sum_univ_succ (fun i ↦ z.val (e i)),Equiv.sum_comp e]
    exact z.property
  apply Subtype.ext
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  refine Fin.cases ?_ h j
  exact add_right_cancel ((congrArg (x.val (e 0) + ·) (Finset.sum_congr rfl
    (fun i _ ↦ (h i).symm))).trans ((sum x).trans (sum y).symm))

def firstConfiguration_aux_old (c : Fin b.size) : Fin (firstConfiguration_aux_n b) :=
  finSumFinEquiv (.inl c)

def firstConfiguration_aux_edge (i j : Fin b.m) : Fin (firstConfiguration_aux_n b) :=
  finSumFinEquiv (.inr (finProdFinEquiv (i,j)))

theorem firstConfiguration_aux_edge_eq (i j) :
    (overQ (firstConfiguration_aux_C b)).col (firstConfiguration_aux_edge b i j) =
      firstConfiguration_aux_ω b (difference i j) := by
  ext r
  obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin (firstConfiguration_aux_q b) ⊕
      Fin (firstConfiguration_aux_r b) ≃ Fin (firstConfiguration_aux_d b)).surjective r
  change ((firstConfiguration_aux_stack b (finSumFinEquiv.symm (finSumFinEquiv k))
      (finSumFinEquiv.symm (finSumFinEquiv (.inr (finProdFinEquiv (i,j))))) : ℤ) : ℚ) =
    Sum.elim (0 : Fin (firstConfiguration_aux_q b) → ℚ) ((difference i j).val ∘ firstConfiguration_aux_up b)
      (finSumFinEquiv.symm (finSumFinEquiv k))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases k with
  | inl k => exact Int.cast_zero
  | inr k =>
    change (firstConfiguration_aux_diff b (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 k : ℚ) =
      (difference i j).val (firstConfiguration_aux_up b k)
    rw [Equiv.symm_apply_apply]
    simp [firstConfiguration_aux_diff,difference,Pi.single_apply,eq_comm]

private theorem firstConfiguration_aux_anchor (i j) (lt : i < j) :
    ∃ a, firstConfiguration_aux_pm
      ((firstConfiguration_aux_C b).col (firstConfiguration_aux_edge b i j))
      ((firstConfiguration_aux_rep (firstConfiguration_aux_C b)).col a) := by
  apply firstConfiguration_aux_surj _ (firstConfiguration_aux_Cunit b)
  intro h
  have t : firstConfiguration_aux_ω b (difference i j) = 0 := by
    rw [← firstConfiguration_aux_edge_eq]
    ext k
    exact Int.cast_eq_zero.mpr (congrFun h k)
  have e := firstConfiguration_aux_injective b (t.trans (map_zero _).symm)
  have a := congrFun (congrArg Subtype.val e) i
  simp [difference,lt.ne] at a

def firstConfiguration_aux_H : Host b.m where
  d := firstConfiguration_aux_d b
  ω := firstConfiguration_aux_ω b
  injective := firstConfiguration_aux_injective b
  h := (firstConfiguration_aux_keep (firstConfiguration_aux_C b)).card
  C := firstConfiguration_aux_rep (firstConfiguration_aux_C b)
  nonzero := fun i ↦ (firstConfiguration_aux_kept _ i).1
  simple := firstConfiguration_aux_simple _ (firstConfiguration_aux_Ctu b)
  units := firstConfiguration_aux_unital _ (firstConfiguration_aux_Cunit b)
  tu := (firstConfiguration_aux_Ctu b).submatrix _ _
  anchor := fun i j lt ↦ (firstConfiguration_aux_anchor b i j lt).choose
  anchored := by
    intro i j lt a
    rw [← firstConfiguration_aux_edge_eq]
    rcases (firstConfiguration_aux_anchor b i j lt).choose_spec with h|h
    · exact Or.inl (funext fun k ↦ congrArg (fun z : ℤ ↦ (z : ℚ)) (congrFun h k))
    right
    ext k
    exact (congrArg (fun z : ℤ ↦ (z : ℚ)) (congrFun h k)).trans (Int.cast_neg _)

end

section

variable (b : Block)

private def firstConfiguration_aux_export (j : Fin b.size) :=
  (firstConfiguration_aux_C b).col (firstConfiguration_aux_old b j)

private def firstConfiguration_aux_T (j : Fin b.size) :=
  Finset.univ.filter fun c ↦ firstConfiguration_aux_pm
    (firstConfiguration_aux_export b j) ((firstConfiguration_aux_H b).C.col c)

private theorem firstConfiguration_aux_pm_unique {m : ℕ} (H : Host m)
    {x : Fin H.d → ℤ} {a c : Fin H.h}
    (ha : firstConfiguration_aux_pm x (H.C.col a))
    (hc : firstConfiguration_aux_pm x (H.C.col c)) : a = c := by
  have nz (i) : (overQ H.C).col i ≠ 0 := by
    intro h
    exact H.nonzero i (funext fun j ↦ Int.cast_eq_zero.mp (show (H.C j i : ℚ) = 0 from congrFun h j))
  by_contra ne
  refine H.simple ne ⟨nz a,nz c,?_⟩
  have pm : firstConfiguration_aux_pm (H.C.col a) (H.C.col c) := by
    rcases ha with rfl|rfl <;> rcases hc with h|h <;>
      simp only [firstConfiguration_aux_pm,neg_eq_iff_eq_neg,neg_neg] at * <;> tauto
  rcases pm with h|h
  · refine ⟨1,?_⟩
    rw [one_smul]
    exact funext fun i ↦ congrArg (fun t : ℤ ↦ (t : ℚ)) (congrFun h i)
  refine ⟨-1,?_⟩
  rw [neg_one_smul]
  exact funext fun i ↦ (congrArg (fun t : ℤ ↦ (t : ℚ)) (congrFun h i)).trans (Int.cast_neg _)

private theorem firstConfiguration_aux_single {n : ℕ} (j : Fin n) :
    (Finset.univ : Finset ↥({j} : Finset (Fin n))) = {⟨j,by simp⟩} := by
  ext i
  simp [Subtype.ext_iff,Finset.mem_singleton.mp i.property]

private def firstConfiguration_aux_site (j : Fin b.size) :
    Site b.size (firstConfiguration_aux_H b) where
  F := {j}
  nonempty := Finset.singleton_nonempty _
  r := 0
  M := 0
  B := ⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩
  tu := by
    intro k f g _ _
    cases k with
    | zero => exact ⟨1,by simp⟩
    | succ k => exact Fin.elim0 (f 0)
  identity := by ext i; exact Fin.elim0 i
  P := Matrix.of fun i _ ↦ firstConfiguration_aux_export b j i
  zeroOn := fun i ↦ Fin.elim0 i
  T := firstConfiguration_aux_T b j
  assigned := Or.inl (Finset.card_le_one.mpr fun _ ha _ hc ↦
    firstConfiguration_aux_pm_unique (firstConfiguration_aux_H b)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2)
  exports := by
    intro z hz
    let a : ↥({j} : Finset (Fin b.size)) := ⟨j,by simp⟩
    have e : (Matrix.of fun i (_ : ↥({j} : Finset (Fin b.size))) ↦
        firstConfiguration_aux_export b j i) *ᵥ z = z a • firstConfiguration_aux_export b j := by
      ext i
      simp only [mulVec,dotProduct,firstConfiguration_aux_single,Finset.sum_singleton,Pi.smul_apply,smul_eq_mul]
      exact mul_comm (firstConfiguration_aux_export b j i) (z a)
    erw [e]
    by_cases h : firstConfiguration_aux_export b j = 0
    · exact Or.inl (by simp [h]; rfl)
    obtain ⟨c,hc⟩ := firstConfiguration_aux_surj _ (firstConfiguration_aux_Cunit b)
      (firstConfiguration_aux_old b j) h
    have g : (z a).natAbs = 1 := by
      have hg := hz.2.2.1
      rw [firstConfiguration_aux_single,Finset.gcd_singleton] at hg
      simpa [a] using hg
    refine Or.inr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩,?_⟩
    change firstConfiguration_aux_pm (firstConfiguration_aux_export b j)
      ((firstConfiguration_aux_H b).C.col c) at hc
    let y : Fin (firstConfiguration_aux_d b) → ℤ := (firstConfiguration_aux_H b).C.col c
    change firstConfiguration_aux_pm (firstConfiguration_aux_export b j) y at hc
    change z a • firstConfiguration_aux_export b j = y ∨ z a • firstConfiguration_aux_export b j = -y
    rcases (show z a = 1 ∨ z a = -1 by omega) with u|u <;>
      rcases hc with t|t <;> simp [u,t]

private def firstConfiguration_aux_E := Matrix.of fun i j ↦ firstConfiguration_aux_export b j i

private theorem firstConfiguration_aux_eq (x : Fin b.size → ℚ) (ξ : zeroSum b.m) :
    overQ (firstConfiguration_aux_E b) *ᵥ x = firstConfiguration_aux_ω b ξ ↔
      (x,ξ) ∈ b.allowedPairs := by
  rw [firstConfiguration_aux_relation]
  let e : Fin (firstConfiguration_aux_q b) ⊕ Fin (firstConfiguration_aux_r b) ≃
      Fin (firstConfiguration_aux_d b) := finSumFinEquiv
  have eq (i) :
      (overQ (firstConfiguration_aux_E b) *ᵥ x) (e i) =
        Sum.elim (overQ (firstConfiguration_aux_A b) *ᵥ x)
          ((overQ (firstConfiguration_aux_Xi b) *ᵥ x) ∘ firstConfiguration_aux_up b) i := by
    have eq (j : Fin b.size) : firstConfiguration_aux_export b j (e i) =
        firstConfiguration_aux_stack b i (.inl j) := by
      change firstConfiguration_aux_stack b (e.symm (e i))
        (finSumFinEquiv.symm (finSumFinEquiv (.inl j))) = _
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    cases i <;> unfold mulVec dotProduct <;>
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun t : ℤ ↦ (t : ℚ) * x j) (eq j)
  have om (i) : firstConfiguration_aux_ω b ξ (e i) =
      Sum.elim (0 : Fin (firstConfiguration_aux_q b) → ℚ) (ξ.val ∘ firstConfiguration_aux_up b) i := by
    change Sum.elim _ _ (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  constructor
  · intro h
    have g (i) := (eq i).symm.trans ((congrFun h (e i)).trans (om i))
    refine ⟨funext fun i ↦ g (.inl i),?_⟩
    let z : zeroSum b.m := ⟨_,firstConfiguration_aux_traces b x⟩
    suffices he : firstConfiguration_aux_ω b z = firstConfiguration_aux_ω b ξ from
      congrArg Subtype.val (firstConfiguration_aux_injective b he)
    ext k
    obtain ⟨i,rfl⟩ := e.surjective k
    rw [om]
    change Sum.elim _ _ (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
    cases i with
    | inl i => rfl
    | inr i => exact g (.inr i)
  rintro ⟨ha,hy⟩
  ext k
  obtain ⟨i,rfl⟩ := e.surjective k
  rw [eq,om,ha,hy]

def firstConfiguration_aux_K : Configuration b where
  newCols := 0
  H := firstConfiguration_aux_H b
  s := b.size
  site := firstConfiguration_aux_site b
  partition := fun f ↦ ⟨f,Finset.mem_singleton_self _,fun i hi ↦ (Finset.mem_singleton.mp hi).symm⟩
  recovers := by
    intro x ξ
    have eq (j : Fin b.size) : overQ (firstConfiguration_aux_site b j).P *ᵥ
        (fun f ↦ Fin.append x (0 : Fin 0 → ℚ) f.val) = x j • (overQ (firstConfiguration_aux_E b)).col j := by
      ext i
      have hv : Fin.append x (0 : Fin 0 → ℚ) j = x j := Fin.append_left x _ j
      change (∑ f : ↥({j} : Finset (Fin b.size)), (firstConfiguration_aux_export b j i : ℚ) *
        Fin.append x (0 : Fin 0 → ℚ) f.val) = x j * (firstConfiguration_aux_export b j i : ℚ)
      rw [firstConfiguration_aux_single,Finset.sum_singleton]
      exact (congrArg (_ * ·) hv).trans (mul_comm _ _)
    rw [← firstConfiguration_aux_eq,coordinatesAtASeparation_aux_expand]
    unfold relation
    dsimp only
    erw [Finset.sum_congr rfl (fun j _ ↦ eq j)]
    apply and_iff_right
    intro j
    change overQ (firstConfiguration_aux_site b j).M *ᵥ
      (fun f ↦ Fin.append x (0 : Fin 0 → ℚ) f.val) = 0
    exact funext fun i ↦ Fin.elim0 i

end

section

open findingSeparation_aux_search

variable {Ω : Type} {E : Env Ω} {b : Ω → Block}

def firstConfiguration_aux_src (b : Block) := Value.pair b.S.input (.idx b.i.val)

private theorem firstConfiguration_aux_εRun
    (hs : SP E (fun u ↦ firstConfiguration_aux_src (b u))) :
    SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_U (b u)))) := by
  have ht := (hs.fst.snd.snd.snd.get (i := fun u ↦ (b u).i) hs.snd).snd.snd
  have hmask : SP E (fun u ↦ .mask (firstConfiguration_aux_V (b u))) := by
    refine ht.len.mask fun F l hj ↦ ?_
    refine ((ht.pull l).get (i := Sigma.snd) hj).fst.congr fun i ↦ ?_
    simp [firstConfiguration_aux_V]
  have hidx := hmask.orderedIndices (r := fun u ↦ (b u).m) fun _ ↦ rfl
  refine hidx.len.vec fun F l hi ↦ ?_
  have hv : SP F (fun i ↦ .idx (firstConfiguration_aux_v (b i.1) i.2).val) := (hidx.pull l).indexAt hi
  have neg := ((ht.pull l).get (i := fun i ↦ firstConfiguration_aux_v (b i.1) i.2) hv).snd
  have sign : SP F (fun i ↦ .rat (firstConfiguration_aux_ε (b i.1) i.2 : ℤ)) := by
    refine (neg.ite (Run.literal F (-1)) (Run.oneQ F)).congr fun i ↦ ?_
    have h : ((b i.1).S.Λ (b i.1).i).sign (firstConfiguration_aux_v (b i.1) i.2) =
        some (firstConfiguration_aux_ε (b i.1) i.2) := (Option.some_get _).symm
    rw [h]
    have e : firstConfiguration_aux_ε (b i.1) i.2 = 1 ∨ firstConfiguration_aux_ε (b i.1) i.2 = -1 :=
      (Int.isUnit_iff.mp (firstConfiguration_aux_ε (b i.1) i.2).isUnit).imp
        (fun e ↦ Units.ext e) (fun e ↦ Units.ext e)
    rcases e with e|e <;> rw [e] <;> norm_num
  refine (ht.len.pull l).vector fun G k hj ↦ ?_
  refine ((hj.eq (hv.pull k)).ite (sign.pull k) (Run.zeroQ G)).congr fun j ↦ ?_
  change _ = Value.rat ((signedUnit _ _ _ : ℤ) : ℚ)
  simp only [signedUnit,Fin.val_inj]
  split <;> simp

private theorem firstConfiguration_aux_dataRun
    (hs : SP E (fun u ↦ firstConfiguration_aux_src (b u))) :
    SP E (fun u ↦ .idx (b u).size) ∧ SP E (fun u ↦ .idx (b u).m) ∧
      SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_A (b u)))) ∧
      SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_Y (b u)))) := by
  have hx := (hs.fst.snd.snd.snd.get (i := fun u ↦ (b u).i) hs.snd).fst
  have hidx := hx.orderedIndices fun _ ↦ rfl
  have hm : SP E (fun u ↦ .mat (overQ (b u).M)) := hs.fst.snd.fst.pickColumns hidx
  have hp : SP E (fun u ↦ .mat (overQ (b u).P)) := hs.fst.snd.snd.fst.pickColumns hidx
  have hb := hm.representingSeparation_aux_shoreChart hx.card.empty
  have ha : SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_A (b u)))) :=
    GroupConstrainedIP.Resign.chartProgram hm hx.card hb
      (fun u ↦ firstConfiguration_aux_tu _) (fun u ↦ (firstConfiguration_aux_F (b u)).basis)
  have hsub := coordinatesAtASeparation_aux_sub hp
    ((hp.representingSeparation_aux_columnsZ hb).representingSeparation_aux_matrixMulZ ha hx.card)
    hx.card
  have hr : SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_R (b u)))) := by
    refine hsub.congr fun u ↦ congrArg Value.mat ?_
    unfold firstConfiguration_aux_R overQ
    rw [Matrix.map_sub _ (map_sub _)]
  have hu := firstConfiguration_aux_εRun hs
  have hxi := hu.representingSeparation_aux_matrixMulZ hr hx.card
  have up : SP E (fun u ↦ .indices fun i ↦ (firstConfiguration_aux_up (b u) i).val) :=
    (hu.len.sub (Run.one E)).vec fun F _ hi ↦ hi.add (Run.one F)
  exact ⟨hx.card,hu.len,ha,hxi.pickRows up⟩

private theorem firstConfiguration_aux_anchorsRun
    (hm : SP E (fun u ↦ .idx (b u).m)) :
    SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_anchors (b u)))) := by
  refine (hm.sub (Run.one E)).vec fun F l hi ↦ ((hm.mul hm).pull l).vector fun G r hj ↦ ?_
  have h := hm.pull (r.trans l)
  have x := h.unpackRow h hj
  have y := h.unpackVertex h hj
  have k := (hi.add (Run.one F)).pull r
  have a := (x.eq k).ite (Run.oneQ G) (Run.zeroQ G)
  have c := (y.eq k).ite (Run.oneQ G) (Run.zeroQ G)
  let u (v : Steps (fun i : Steps (fun u ↦ (b u).m - 1) ↦ (b i.1).m * (b i.1).m)) :=
    firstConfiguration_aux_up (b v.1.1) v.1.2
  let s := fun v : Steps (fun i : Steps (fun u ↦ (b u).m - 1) ↦ (b i.1).m * (b i.1).m) ↦
    finProdFinEquiv.symm v.2
  have one : SP G (fun v ↦ .rat (if (s v).1 = u v then (1 : ℤ) else 0)) := by
    refine a.congr fun v ↦ ?_
    change (if (s v).1.val = (u v).val then _ else _) = _
    simp only [Fin.val_inj]
    split <;> simp
  have two : SP G (fun v ↦ .rat (if (s v).2 = u v then (1 : ℤ) else 0)) := by
    refine c.congr fun v ↦ ?_
    change (if (s v).2.val = (u v).val then _ else _) = _
    simp only [Fin.val_inj]
    split <;> simp
  refine (one.subQ two).congr fun v ↦ congrArg Value.rat ?_
  change _ = (((if (s v).1 = u v then (1 : ℤ) else 0) -
    (if (s v).2 = u v then (1 : ℤ) else 0) : ℤ) : ℚ)
  split_ifs <;> norm_num

end

section

variable {Ω : Type} {E : Env Ω} {n d : Ω → ℕ} {b : Ω → Block}

private theorem firstConfiguration_aux_stackAppend {p q r s : ℕ}
    (A : Matrix (Fin p) (Fin r) ℤ) (B : Matrix (Fin p) (Fin s) ℤ)
    (C : Matrix (Fin q) (Fin r) ℤ) (D : Matrix (Fin q) (Fin s) ℤ) :
    Value.vec (p+q) (Fin.append
      (fun i ↦ Value.rats (overQ (findingSeparation_aux_search.append A B) i))
      (fun i ↦ Value.rats (overQ (findingSeparation_aux_search.append C D) i))) =
      Value.mat (overQ ((fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)) := by
  apply congrArg (Value.vec _)
  funext i
  induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;>
    apply congrArg (Value.vec _) <;> funext j <;> induction j using Fin.addCases <;>
    simp [overQ,findingSeparation_aux_search.append]

private theorem firstConfiguration_aux_Crun (hs : SP E (fun u ↦ firstConfiguration_aux_src (b u))) :
    SP E (fun u ↦ .idx (b u).size) ∧ SP E (fun u ↦ .idx (b u).m) ∧
    SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_C (b u)))) := by
  obtain ⟨hn,hm,ha,hy⟩ := firstConfiguration_aux_dataRun hs
  have hc := firstConfiguration_aux_anchorsRun hm
  have hz : SP E (fun u ↦ .mat (overQ (0 : Matrix (Fin (firstConfiguration_aux_q (b u)))
      (Fin ((b u).m * (b u).m)) ℤ))) := by
    refine ha.len.vec fun F l _ ↦ ((hm.mul hm).pull l).vector fun G k _ ↦ ?_
    exact (Run.zeroQ G).congr fun i ↦ congrArg Value.rat Int.cast_zero.symm
  refine ⟨hn,hm,((ha.representingSeparation_aux_appendColumnsZ hz).appendArray
    (hy.representingSeparation_aux_appendColumnsZ hc)).congr fun u ↦ ?_⟩
  exact firstConfiguration_aux_stackAppend _ _ _ _

private theorem firstConfiguration_aux_equalRun {x y : ∀ u, Fin (d u) → ℤ}
    (hx : SP E (fun u ↦ .integerVector (x u))) (hy : SP E (fun u ↦ .integerVector (y u))) :
    SP E (fun u ↦ .bit (decide (x u = y u))) := by
  have test : SP E (fun u ↦ .bit (decide (∀ i, (x u i : ℚ) = (y u i : ℚ)))) :=
    hx.len.all fun _ l hi ↦ ((hx.pull l).entry hi).eqQ ((hy.pull l).entry hi)
  exact test.iff fun _ ↦ by simp [funext_iff]

private theorem firstConfiguration_aux_pmRun {x y : ∀ u, Fin (d u) → ℤ}
    (hx : SP E (fun u ↦ .integerVector (x u))) (hy : SP E (fun u ↦ .integerVector (y u))) :
    SP E (fun u ↦ .bit (decide (firstConfiguration_aux_pm (x u) (y u)))) := by
  have hneg : SP E (fun u ↦ .integerVector (-y u)) := by
    refine hy.len.vector fun F l hi ↦ ?_
    exact ((hy.pull l).entry hi).negQ.congr fun _ ↦ congrArg Value.rat (Int.cast_neg _).symm
  exact ((firstConfiguration_aux_equalRun hx hy).disj
    (firstConfiguration_aux_equalRun hx hneg)).iff fun _ ↦ Iff.rfl

private theorem firstConfiguration_aux_eligibleRun {A : ∀ u, Matrix (Fin (d u)) (Fin (n u)) ℤ}
    {j : ∀ u, Fin (n u)} (ha : SP E (fun u ↦ .mat (overQ (A u))))
    (hj : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide (firstConfiguration_aux_eligible (A u) (j u)))) := by
  have h : SP E (fun u ↦ .integerVector ((A u).col (j u))) := ha.matrixColumn hj
  have z : SP E (fun u ↦ .integerVector (0 : Fin (d u) → ℤ)) :=
    ha.len.vector fun F _ _ ↦ (Run.zeroQ F).congr fun _ ↦ congrArg Value.rat Int.cast_zero.symm
  have e : SP E (fun u ↦ .bit (decide (∀ i, (A u).col (j u) ≠ -Pi.single i 1))) := by
    refine ha.len.all fun F l hi ↦ ?_
    have w : SP F (fun i ↦ .integerVector (-Pi.single i.2 1 : Fin (d i.1) → ℤ)) := by
      refine (ha.len.pull l).vector fun G r hk ↦ ?_
      refine ((hk.eq (hi.pull r)).ite (Run.literal G (-1)) (Run.zeroQ G)).congr fun k ↦ ?_
      simp only [Pi.neg_apply,Pi.single_apply,Fin.val_inj]
      split <;> simp
    exact (firstConfiguration_aux_equalRun (h.pull l) w).neg
  exact ((firstConfiguration_aux_equalRun h z).neg.conj e).iff fun _ ↦ Iff.rfl

theorem firstConfiguration_aux_keepRun {A : ∀ u, Matrix (Fin (d u)) (Fin (n u)) ℤ}
    (ha : SP E (fun u ↦ .mat (overQ (A u)))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mask (firstConfiguration_aux_keep (A u))) := by
  refine hn.mask fun F l hj ↦ ?_
  have h : SP F (fun j ↦ .bit (decide (∀ i, i < j.2 → firstConfiguration_aux_eligible (A j.1) i →
      ¬firstConfiguration_aux_pm ((A j.1).col j.2) ((A j.1).col i)))) := by
    refine (hn.pull l).all fun G r hi ↦ ?_
    have m := ha.pull (r.trans l)
    have pm := firstConfiguration_aux_pmRun (Ω := Steps (fun i : Steps n ↦ n i.1))
      (x := fun i ↦ (A i.1.1).col i.1.2) (y := fun i ↦ (A i.1.1).col i.2)
      (m.matrixColumn (hj.pull r)) (m.matrixColumn hi)
    exact (hi.lt (hj.pull r)).imp ((firstConfiguration_aux_eligibleRun m hi).imp pm.neg)
  exact ((firstConfiguration_aux_eligibleRun (ha.pull l) hj).conj h).iff fun _ ↦
    by simp [firstConfiguration_aux_keep]

end

section

variable {Ω : Type} {E : Env Ω} {b : Ω → Block}

private theorem firstConfiguration_aux_lookup {m : Ω → ℕ} {H : ∀ u, Host (m u)}
    {v : ∀ u, Fin (H u).d → ℤ} {j : ∀ u, Fin (H u).h}
    (hc : SP E (fun u ↦ .mat (overQ (H u).C))) (hn : SP E (fun u ↦ .idx (H u).h))
    (hv : SP E (fun u ↦ .integerVector (v u)))
    (hit : ∀ u, firstConfiguration_aux_pm (v u) ((H u).C.col (j u))) :
    SP E (fun u ↦ .idx (j u).val) := by
  let R := fun u i ↦ firstConfiguration_aux_pm (v u) ((H u).C.col i)
  have ex : ∀ u, ∃ i, R u i := fun u ↦ ⟨j u,hit u⟩
  refine (hn.selectIndex (R := R) ex ?_).congr fun u ↦ ?_
  · intro F l hi
    exact firstConfiguration_aux_pmRun (hv.pull l) ((hc.pull l).matrixColumn hi)
  exact congrArg (fun i : Fin (H u).h ↦ Value.idx i.val)
    (firstConfiguration_aux_pm_unique (H u) (pick_spec (ex u)) (hit u))

private theorem firstConfiguration_aux_positive (b : Block) (j k : Fin b.m) (h : j < k) :
    let H := firstConfiguration_aux_H b
    (firstConfiguration_aux_C b).col (firstConfiguration_aux_edge b j k) = H.C.col (H.anchor j k h) ↔
      H.ω (difference j k) = (overQ H.C).col (H.anchor j k h) := by
  intro H
  change _ ↔ firstConfiguration_aux_ω b (difference j k) = _
  rw [← firstConfiguration_aux_edge_eq]
  constructor
  · exact fun e ↦ funext fun i ↦ congrArg (fun z : ℤ ↦ (z : ℚ)) (congrFun e i)
  exact fun e ↦ funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun e i)

private theorem firstConfiguration_aux_hostRun
    (hc : SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_C (b u)))))
    (hn : SP E (fun u ↦ .idx (b u).size)) (hm : SP E (fun u ↦ .idx (b u).m))
    (hd : SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_H (b u)).C)))
    (hh : SP E (fun u ↦ .idx (firstConfiguration_aux_H (b u)).h)) :
    SP E (fun u ↦ (firstConfiguration_aux_H (b u)).input) := by
  refine hh.both (hd.both (hm.vec fun F l hj ↦ (hm.pull l).vec fun G r hk ↦ ?_))
  let cmp := fun i : Steps (fun i : Steps (fun u ↦ (b u).m) ↦ (b i.1).m) ↦ i.1.2 < i.2
  have t : SP G (fun i ↦ .bit (decide (cmp i))) := (hj.pull r).lt hk
  apply t.branch
  · let s := G.on_lift cmp
    let p := s.trans (r.trans l)
    let B := fun i : {i // cmp i} ↦ b i.val.1.1
    let H := fun i ↦ firstConfiguration_aux_H (B i)
    let v := fun i : {i // cmp i} ↦ (firstConfiguration_aux_C (B i)).col
      (firstConfiguration_aux_edge (B i) i.val.1.2 i.val.2)
    let a := fun i : {i // cmp i} ↦ (H i).anchor i.val.1.2 i.val.2 i.property
    have idx : SP (G.on cmp) (fun i ↦ .idx
        (firstConfiguration_aux_edge (B i) i.val.1.2 i.val.2).val) :=
      (hn.pull p).add ((hm.pull p).packIndex (hj.pull (s.trans r)) (hk.pull s))
    have hv : SP (G.on cmp) (fun i ↦ .integerVector (v i)) := (hc.pull p).matrixColumn idx
    have ha := firstConfiguration_aux_lookup (H := H) (j := a) (hd.pull p) (hh.pull p) hv
      (fun i ↦ (firstConfiguration_aux_anchor (B i) _ _ i.property).choose_spec)
    have hs := firstConfiguration_aux_equalRun hv
      (y := fun i ↦ (H i).C.col (a i)) ((hd.pull p).matrixColumn ha)
    refine (ha.both hs).congr fun i ↦ ?_
    rw [dite_eq_left (show i.val.1.2 < i.val.2 from i.property)]
    exact congrArg (fun t ↦ Value.pair (.idx (a i).val) (.bit t))
      (decide_eq_decide.mpr (firstConfiguration_aux_positive (B i) _ _ i.property))
  · exact (Run.no _).congr fun i ↦ by rw [dite_eq_right (show ¬i.val.1.2 < i.val.2 from i.property)]

private theorem firstConfiguration_aux_empty {v : ∀ _ : Ω, Fin 0 → Value} :
    SP E (fun u ↦ .vec 0 (v u)) :=
  (Run.zero E).empty.congr fun _ ↦ Value.vec_eq rfl fun i ↦ Fin.elim0 i

set_option maxHeartbeats 800000 in
private theorem firstConfiguration_aux_siteRun {j : ∀ u, Fin (b u).size}
    (hc : SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_C (b u)))))
    (hn : SP E (fun u ↦ .idx (b u).size)) (hj : SP E (fun u ↦ .idx (j u).val))
    (hd : SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_H (b u)).C)))
    (hh : SP E (fun u ↦ .idx (firstConfiguration_aux_H (b u)).h)) :
    SP E (fun u ↦ (firstConfiguration_aux_site (b u) (j u)).encode) := by
  have hF : SP E (fun u ↦ .mask ({j u} : Finset (Fin (b u).size))) :=
    hn.mask fun _ l hi ↦ (hi.eqFin (hj.pull l)).iff fun _ ↦ Finset.mem_singleton.symm
  have hv : SP E (fun u ↦ .integerVector (firstConfiguration_aux_export (b u) (j u))) :=
    hc.matrixColumn (t := fun u ↦ firstConfiguration_aux_old (b u) (j u)) hj
  have ht : SP E (fun u ↦ .mask (firstConfiguration_aux_T (b u) (j u))) := by
    refine hh.mask fun F l hi ↦ ?_
    refine (firstConfiguration_aux_pmRun (E := F)
      (d := fun i ↦ (firstConfiguration_aux_H (b i.1)).d)
      (x := fun i ↦ firstConfiguration_aux_export (b i.1) (j i.1)) (hv.pull l)
      (y := fun i ↦ (firstConfiguration_aux_H (b i.1)).C.col i.2)
      ((hd.pull l).matrixColumn hi)).iff fun i ↦ ?_
    exact ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
      fun h ↦ (Finset.mem_filter.mp h).2⟩
  have hp : SP E (fun u ↦ .integerMatrix ((firstConfiguration_aux_site (b u) (j u)).P.submatrix
      id ((firstConfiguration_aux_site (b u) (j u)).F.orderIsoOfFin rfl))) := by
    refine hv.len.vec fun F l hi ↦ ?_
    have h := (hv.pull l).entry hi
    exact (hF.card.pull l).vec fun G r _ ↦ h.pull r
  exact hF.both (firstConfiguration_aux_empty.both
    (firstConfiguration_aux_empty.both (hp.both ht)))

theorem firstConfiguration_aux_program (hs : SP E (fun u ↦ firstConfiguration_aux_src (b u))) :
    SP E (fun u ↦ (firstConfiguration_aux_K (b u)).encode) := by
  obtain ⟨hn,hm,hc⟩ := firstConfiguration_aux_Crun hs
  have hk := firstConfiguration_aux_keepRun hc (hn.add (hm.mul hm))
  have hd : SP E (fun u ↦ .mat (overQ (firstConfiguration_aux_H (b u)).C)) :=
    hc.pickColumns (hk.orderedIndices fun _ ↦ rfl)
  have hh := firstConfiguration_aux_hostRun hc hn hm hd hk.card
  exact (hn.both (Run.zero E)).both (hh.both (hn.vec fun _ l hi ↦ firstConfiguration_aux_siteRun
    (b := fun i : Steps (fun u ↦ (b u).size) ↦ b i.1) (j := Sigma.snd) (hc.pull l) (hn.pull l) hi (hd.pull l) (hk.card.pull l)))

end
end GroupOptimization.DeltaModularIP
end
