import GroupOptimization.DeltaModularIP.PreliminariesAndMainProofs.InterfaceTableRuleHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared

/-! ## Spaces along a tree -/

open Interface

/-! ### Row selection on the projection -/

-- Subtract the minimum-norm solution with the same image. The remaining
-- vector lies in the kernel, and every kernel vector is fixed.
open GroupSFM GroupSFM.Elimination in
private def countingInterfaceValues_aux_project {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℚ) :=
  1 - (compressed A)ᵀ * (compressed A * (compressed A)ᵀ)⁻¹ * compressed A

open GroupSFM GroupSFM.Elimination in
private theorem countingInterfaceValues_aux_project_spec {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℚ) (x : Fin n → ℚ) :
    A *ᵥ (countingInterfaceValues_aux_project A *ᵥ x) = 0 ∧ (A *ᵥ x = 0 → countingInterfaceValues_aux_project A *ᵥ x = x) := by
  rw [countingInterfaceValues_aux_project,sub_mulVec,one_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  constructor
  · rw [mulVec_sub,sub_eq_zero]
    exact ((solve_iff A (A *ᵥ x)).mpr ⟨x,rfl⟩).symm
  · intro h
    have e : compressed A *ᵥ x = 0 := funext fun j ↦ congrFun h (selected A j)
    rw [e,mulVec_zero,mulVec_zero,sub_zero]

private structure countingInterfaceValues_aux_job where
  E : Type
  [fin : Fintype E]
  n : ℕ
  m : ℕ
  r : ℕ
  s : ℕ
  L : RationalSpace E
  S : Set E
  Q : Matrix (Fin r) E ℤ
  P : Matrix (Fin s) S ℤ
  coord : Fin n ≃ E
  col : Fin m ≃ S
  ker : kernel Q = L
  eq : kernel P ⊓ proj L S = sect L S

attribute [local instance] countingInterfaceValues_aux_job.fin

namespace countingInterfaceValues_aux_job

variable (J : countingInterfaceValues_aux_job)

private abbrev k := conn J.L J.S

private def M := J.Q.submatrix id J.coord

private def C := J.P.submatrix id J.col

private def f (i : Fin J.m) := J.coord.symm (J.col i).val

private def D : Matrix (Fin J.m) (Fin J.n) ℤ :=
  Matrix.of fun i j ↦ if J.f i = j then 1 else 0

private def U := J.C * J.D

-- Rows of H are the functionals on the projection pulled back along
-- a surjection onto L. Greedy row selection therefore tests independence
-- on the projection without using a translate or any box endpoints.
private def H := overQ J.U * countingInterfaceValues_aux_project (overQ J.M)

private def equations := equationInput J.Q J.P J.coord J.col

private theorem m_le : J.m ≤ J.n := by
  have h := Fintype.card_le_of_injective J.f
    (J.coord.symm.injective.comp (Subtype.val_injective.comp J.col.injective))
  simpa using h

private theorem Mval (x : J.E → ℚ) :
    overQ J.M *ᵥ (x ∘ J.coord) = overQ J.Q *ᵥ x := by
  funext i
  exact Fintype.sum_equiv J.coord _ _ (fun _ ↦ rfl)

private theorem Uval (x : Fin J.n → ℚ) :
    overQ J.U *ᵥ x = overQ J.P *ᵥ (fun j ↦ x (J.coord.symm j.val)) := by
  have e : overQ J.D *ᵥ x = x ∘ J.f := by
    funext i
    simp [D,overQ,mulVec,dotProduct,ite_mul]
  have mul : overQ J.U = overQ J.C * overQ J.D := by
    ext i j
    simp [U,overQ,Matrix.mul_apply]
  rw [mul,← mulVec_mulVec,e]
  funext i
  exact Fintype.sum_equiv J.col _ _ (fun _ ↦ rfl)

private theorem range :
    LinearMap.range J.H.mulVecLin = (proj J.L J.S).map (overQ J.P).mulVecLin := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    let w := countingInterfaceValues_aux_project (overQ J.M) *ᵥ x
    have e : (w ∘ J.coord.symm) ∘ J.coord = w := by ext; simp
    have h : w ∘ J.coord.symm ∈ J.L := by
      rw [← J.ker]
      change overQ J.Q *ᵥ _ = 0
      rw [← J.Mval,e]
      exact (countingInterfaceValues_aux_project_spec _ _).1
    refine ⟨_,⟨_,h,rfl⟩,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,H,← mulVec_mulVec,J.Uval]
    rfl
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [← J.ker] at hx
    have h : overQ J.M *ᵥ (x ∘ J.coord) = 0 := (J.Mval x).trans hx
    refine ⟨x ∘ J.coord,?_⟩
    rw [mulVecLin_apply,mulVecLin_apply,H,← mulVec_mulVec,(countingInterfaceValues_aux_project_spec _ _).2 h,J.Uval]
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    rfl

private theorem rank : J.H.rank = J.k := by
  have h := Binary.finrank_map_add_finrank_inf_ker (proj J.L J.S) (overQ J.P).mulVecLin
  change finrank ℚ _ + finrank ℚ ↥(proj J.L J.S ⊓ kernel J.P) = _ at h
  rw [inf_comm,J.eq] at h
  change finrank ℚ (LinearMap.range J.H.mulVecLin) = _
  rw [J.range]
  unfold k conn
  omega

private def I : Fin J.k ↪ Fin J.s :=
  ⟨IP.Greedy.order J.H ∅ J.rank, fun _ _ h ↦
    (IP.Greedy.order_spec J.H ∅ J.rank).2.injective (congrArg J.H h)⟩

private def A := J.P.submatrix J.I id

private def rows := Value.indices fun i ↦ (J.I i).val

private theorem k_le : J.k ≤ J.s := by
  simpa using Fintype.card_le_of_injective J.I J.I.injective

private theorem selectedKernel : kernel J.A ⊓ proj J.L J.S = sect J.L J.S := by
  rw [← J.eq]
  ext x
  simp only [Submodule.mem_inf,kernel,LinearMap.mem_ker,mulVecLin_apply]
  refine ⟨fun ⟨h,hx⟩ ↦ ⟨?_,hx⟩,fun ⟨h,hx⟩ ↦ ⟨funext fun i ↦ congrFun h (J.I i),hx⟩⟩
  have y : overQ J.P *ᵥ x ∈ LinearMap.range J.H.mulVecLin := by
    rw [J.range]
    exact ⟨x,hx,rfl⟩
  obtain ⟨z,hz⟩ := y
  rw [← hz,mulVecLin_apply,← mulVec_zero J.H]
  apply GroupSFM.Elimination.compressed_eq
  rw [mulVec_zero]
  funext j
  let i : Fin J.k := Fin.cast ((GroupSFM.Elimination.count_eq J.H).trans J.rank) j
  have e : GroupSFM.Elimination.selected J.H j = J.I i := by
    apply Fin.ext
    rfl
  change (J.H *ᵥ z) (GroupSFM.Elimination.selected J.H j) = 0
  rw [e,← mulVecLin_apply,hz]
  exact congrFun h i

end countingInterfaceValues_aux_job
open GroupSFM GroupSFM.Elimination GroupConstrainedIP.Certificates

section

variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ} {J : Ω → countingInterfaceValues_aux_job}

private theorem countingInterfaceValues_aux_projectCode {A : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℚ}
    (ha : SP E (fun i ↦ .mat (A i))) (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .mat (countingInterfaceValues_aux_project (A i))) := by
  have hr := ha.greedyOrder (r:=fun i ↦ count (A i)) ha.len.empty fun _ ↦ (count_eq _).symm
  have hc := ha.pickRows hr
  have hi := hc.rowGram.invertQ fun _ ↦ compressed_gram _
  have h := ((hc.transposed hn).matrixMul hi hc.len).matrixMul hc hn
  refine hn.vec fun _ f j ↦ (hn.pull f).vector fun W g a ↦ ?_
  have d := ((j.pull g).eq a).ite (Run.oneQ W) (Run.zeroQ W)
  have v := (((h.pull f).line j).pull g).entry a
  have e : SP W (fun i ↦ .rat (if i.1.2 = i.2 then 1 else 0)) := by
    refine d.congr fun i ↦ ?_
    simp only [Fin.ext_iff]
    split <;> rfl
  exact (e.subQ v).congr fun i ↦ by rw [countingInterfaceValues_aux_project,Matrix.sub_apply,Matrix.one_apply];rfl

private theorem countingInterfaceValues_aux_Ucode (h : SP E (fun i ↦ (J i).equations)) :
    SP E (fun i ↦ .mat (overQ (J i).U)) := by
  have n := h.fst.fst
  have ids : SP E (fun i ↦ .indices fun j ↦ ((J i).f j).val) := h.snd.fst
  have hd : SP E (fun i ↦ .mat (overQ (J i).D)) := by
    refine ids.len.vec fun _ f j ↦ (n.pull f).vector fun W g a ↦ ?_
    have l := ((ids.pull f).indexAt j).pull g
    refine ((l.eq a).ite (Run.oneQ W) (Run.zeroQ W)).congr fun i ↦ ?_
    simp only [overQ,Matrix.map_apply,countingInterfaceValues_aux_job.D,Matrix.of_apply,Fin.ext_iff]
    split <;> simp
  have mat : SP E (fun i ↦ .mat (overQ (J i).C)) := h.snd.snd
  exact (mat.matrixMul hd n).congr fun i ↦ by simp only [countingInterfaceValues_aux_job.U,overQ,Matrix.map_mul]

private theorem countingInterfaceValues_aux_pickCode (h : SP E (fun i ↦ (J i).equations)) :
    SP E (fun i ↦ (J i).rows) := by
  have n := h.fst.fst
  have m : SP E (fun i ↦ .mat (overQ (J i).M)) := h.fst.snd
  have a := (countingInterfaceValues_aux_Ucode (J:=J) h).matrixMul (countingInterfaceValues_aux_projectCode m n) n
  exact a.greedyOrder a.len.empty (fun i ↦ (J i).rank)

end

/-! ### Solving the equations with a common denominator -/

private def countingInterfaceValues_aux_basis {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℤ) :=
  A.submatrix (selected (overQ A)) id

private def countingInterfaceValues_aux_gram {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℤ) :=
  countingInterfaceValues_aux_basis A * (countingInterfaceValues_aux_basis A)ᵀ

private theorem countingInterfaceValues_aux_gramCast {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℤ) :
    overQ (countingInterfaceValues_aux_gram A) = compressed (overQ A) * (compressed (overQ A))ᵀ := by
  exact Matrix.map_mul (L:=countingInterfaceValues_aux_basis A) (M:=(countingInterfaceValues_aux_basis A)ᵀ) (f:=Int.castRingHom ℚ)

private def countingInterfaceValues_aux_inv {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℤ) : IP.Lattice.Inverse (countingInterfaceValues_aux_gram A) :=
  IP.Lattice.Inverse.ofDet (by
    have h := compressed_gram (overQ A)
    rwa [← countingInterfaceValues_aux_gramCast,← IP.Lattice.Inverse.detCast,ne_eq,Int.cast_eq_zero] at h)

-- The inverse of the compressed Gram matrix contributes its absolute
-- determinant to the common denominator. The remaining factor d clears
-- the right-hand side.
private def countingInterfaceValues_aux_frac {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℤ)
    (b : Fin p → ℤ) (d : ℕ) (hd : 0 < d) : IP.Fractions n where
  num := (countingInterfaceValues_aux_basis A)ᵀ *ᵥ ((countingInterfaceValues_aux_inv A).num *ᵥ (b ∘ selected (overQ A)))
  den := fun _ ↦ (countingInterfaceValues_aux_inv A).den * d
  pos := fun _ ↦ Nat.mul_pos (countingInterfaceValues_aux_inv A).pos hd

private theorem countingInterfaceValues_aux_fracVal {p n : ℕ} (A : Matrix (Fin p) (Fin n) ℤ)
    (b : Fin p → ℤ) (d : ℕ) (hd : 0 < d) (y : Fin p → ℚ)
    (hy : (fun j ↦ (b j : ℚ)) = (d : ℚ) • y) :
    (countingInterfaceValues_aux_frac A b d hd).val = candidate (overQ A) y := by
  have hb : (fun j ↦ ((b ∘ selected (overQ A)) j : ℚ)) =
      (d : ℚ) • (y ∘ selected (overQ A)) :=
    funext fun j ↦ congrFun hy (selected _ j)
  have eq : (fun j ↦ ((countingInterfaceValues_aux_frac A b d hd).num j : ℚ)) =
      ((countingInterfaceValues_aux_inv A).den : ℚ) • ((d : ℚ) • candidate (overQ A) y) := by
    change (fun j ↦ (((countingInterfaceValues_aux_basis A)ᵀ *ᵥ ((countingInterfaceValues_aux_inv A).num *ᵥ (b ∘ selected (overQ A)))) j : ℚ)) = _
    rw [← interfaceTableRule_aux_cast,← interfaceTableRule_aux_cast,hb,(countingInterfaceValues_aux_inv A).num_cast,countingInterfaceValues_aux_gramCast,smul_mulVec,
      mulVec_smul,mulVec_smul,mulVec_smul]
    rfl
  funext i
  have h : (0 : ℚ) < (countingInterfaceValues_aux_inv A).den := by exact_mod_cast (countingInterfaceValues_aux_inv A).pos
  have g : (0 : ℚ) < d := by exact_mod_cast hd
  rw [IP.Fractions.val,div_eq_iff (by exact_mod_cast ((countingInterfaceValues_aux_frac A b d hd).pos i).ne'),
    show (((countingInterfaceValues_aux_frac A b d hd).num i : ℤ) : ℚ) = _ from congrFun eq i]
  simp only [Pi.smul_apply,smul_eq_mul,countingInterfaceValues_aux_frac,Nat.cast_mul]
  ring

private theorem countingInterfaceValues_aux_fracCode {Ω : Type*} {E : Env Ω} {p n d : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ} {b : ∀ i, Fin (p i) → ℤ}
    (ha : SP E (fun i ↦ .mat (overQ (A i)))) (hn : SP E (fun i ↦ .idx (n i)))
    (hb : SP E (fun i ↦ .integerVector (b i))) (hd : SP E (fun i ↦ .rat (d i)))
    (pos : ∀ i, 0 < d i) :
    SP E (fun i ↦ .fractions (countingInterfaceValues_aux_frac (A i) (b i) (d i) (pos i))) := by
  have hr := ha.greedyOrder (r:=fun i ↦ count (overQ (A i))) ha.len.empty fun _ ↦ (count_eq _).symm
  have hc := ha.pickRows hr
  have hg : SP E (fun i ↦ .mat (overQ (countingInterfaceValues_aux_gram (A i)))) :=
    hc.rowGram.congr fun i ↦ congrArg Value.mat (countingInterfaceValues_aux_gramCast (A i)).symm
  have inv := hg.integerInverse fun i ↦ countingInterfaceValues_aux_inv (A i)
  have vals := inv.snd.mulVec (hb.vectorSelect hr)
  have prod := (hc.transposed hn).mulVec vals
  refine Run.both (prod.congr ?_) (hn.vector fun _ f j ↦ ((inv.fst.mulQ hd).pull f).congr ?_)
  · intro i
    apply congrArg Value.rats
    change overQ (countingInterfaceValues_aux_basis (A i))ᵀ *ᵥ (overQ (countingInterfaceValues_aux_inv (A i)).num *ᵥ
      (fun j ↦ ((b i ∘ selected (overQ (A i))) j : ℚ))) = _
    rw [interfaceTableRule_aux_cast,interfaceTableRule_aux_cast]
    rfl
  · intro i
    simp only [countingInterfaceValues_aux_frac,Nat.cast_mul]

namespace countingInterfaceValues_aux_job

variable (J : countingInterfaceValues_aux_job)

private theorem onto (b : Fin J.k → ℚ) :
    ∃ x ∈ J.L, overQ J.A *ᵥ (fun j ↦ x j.val) = b := by
  let V := J.H.submatrix J.I id
  have h : (V * Vᵀ).det ≠ 0 := (IP.Greedy.gram _).mpr (IP.Greedy.order_spec J.H ∅ J.rank).2
  let w := Vᵀ *ᵥ ((V * Vᵀ)⁻¹ *ᵥ b)
  have e : V *ᵥ w = b := by
    unfold w
    rw [mulVec_mulVec,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      one_mulVec]
  have r : J.H *ᵥ w ∈ LinearMap.range J.H.mulVecLin := ⟨w,rfl⟩
  rw [J.range] at r
  obtain ⟨_,⟨x,hx,rfl⟩,hw⟩ := r
  refine ⟨x,hx,funext fun i ↦ ?_⟩
  exact (congrFun hw (J.I i)).trans (congrFun e i)

-- Solve for a full vector. The first block enforces the given translate,
-- and the second prescribes the selected values on its restriction to S.
private def sys := stack J.M (J.U.submatrix J.I id)

private def rhs (y : IP.Fractions J.n) (τ : Fin J.k → ℤ) :=
  Fin.append (J.M *ᵥ clearVec y) ((factor y : ℤ) • τ)

private def target (y : IP.Fractions J.n) (τ : Fin J.k → ℤ) :=
  Fin.append (overQ J.M *ᵥ y.val) (fun i ↦ (τ i : ℚ))

private theorem rhsCast (y : IP.Fractions J.n) (τ : Fin J.k → ℤ) :
    (fun i ↦ (J.rhs y τ i : ℚ)) = (factor y : ℚ) • J.target y τ := by
  have e := interfaceTableRule_aux_cast J.M (clearVec y)
  change overQ J.M *ᵥ Polyhedra.intVec ℚ (clearVec y) = _ at e
  rw [cleared,mulVec_smul] at e
  funext i
  cases i using Fin.addCases with
  | left j =>
    simpa only [rhs,target,Pi.smul_apply,Fin.append_left] using (congrFun e j).symm
  | right j => simp [rhs,target]

private theorem system (y : IP.Fractions J.n) (τ : Fin J.k → ℤ) (v : Fin J.n → ℚ) :
    overQ J.sys *ᵥ v = J.target y τ ↔ overQ J.M *ᵥ v = overQ J.M *ᵥ y.val ∧
      overQ J.A *ᵥ (fun j ↦ v (J.coord.symm j.val)) = (fun i ↦ (τ i : ℚ)) := by
  have e : overQ J.A *ᵥ (fun j ↦ v (J.coord.symm j.val)) =
      (overQ J.U *ᵥ v) ∘ J.I := by rw [J.Uval];rfl
  rw [e]
  simp only [funext_iff,Fin.forall_fin_add,sys,target,overQ,mulVec,Matrix.map_apply,
    stack_left,stack_right,Fin.append_left,Fin.append_right,Function.comp_apply,submatrix_apply,id_eq]

private def full (y : IP.Fractions J.n) (τ : Fin J.k → ℤ) :=
  countingInterfaceValues_aux_frac J.sys (J.rhs y τ) (factor y) (positive y)

private def x (y : IP.Fractions J.n) (τ : Fin J.k → ℤ) : IP.Fractions J.m :=
  ⟨(J.full y τ).num ∘ J.f,(J.full y τ).den ∘ J.f,fun j ↦ (J.full y τ).pos (J.f j)⟩

private theorem solution (y : IP.Fractions J.n) (τ : Fin J.k → ℤ)
    (y₀ : J.E → ℚ) (hy : y.val = y₀ ∘ J.coord) :
    (J.x y τ).val ∘ J.col.symm ∈ solutions J.L y₀ J.S J.A τ := by
  have h : ∃ v, overQ J.sys *ᵥ v = J.target y τ := by
    obtain ⟨w,hw,e⟩ := J.onto ((fun i ↦ (τ i : ℚ)) - overQ J.A *ᵥ (fun j ↦ y₀ j.val))
    rw [← J.ker] at hw
    change overQ J.Q *ᵥ w = 0 at hw
    refine ⟨(w+y₀) ∘ J.coord,(J.system y τ _).mpr ⟨?_,?_⟩⟩
    · rw [hy,J.Mval,J.Mval,mulVec_add,hw,zero_add]
    · simp only [Function.comp_apply,Equiv.apply_symm_apply]
      change overQ J.A *ᵥ ((fun j ↦ w j.val) + (fun j ↦ y₀ j.val)) = _
      rw [mulVec_add,e,sub_add_cancel]
  have a : overQ J.sys *ᵥ (J.full y τ).val = J.target y τ := by
    rw [full,countingInterfaceValues_aux_fracVal _ _ _ _ _ (J.rhsCast y τ)]
    exact (solve_iff _ _).mpr h
  obtain ⟨b,c⟩ := (J.system y τ _).mp a
  let v := (J.full y τ).val ∘ J.coord.symm
  have eq : (J.x y τ).val ∘ J.col.symm = (fun j ↦ v j.val) := by
    funext j
    change (J.full y τ).val (J.f (J.col.symm j)) = _
    simp [f,v]
  rw [eq]
  refine ⟨⟨v - y₀,?_,rfl⟩,c⟩
  rw [← J.ker]
  change overQ J.Q *ᵥ (v - y₀) = 0
  have e : v ∘ J.coord = (J.full y τ).val := by ext; simp [v]
  rw [mulVec_sub,← J.Mval,← J.Mval,e,b,hy,sub_self]

end countingInterfaceValues_aux_job

namespace countingInterfaceValues_aux_job

variable (J : countingInterfaceValues_aux_job)

private def request (y : IP.Fractions J.n) (τ : Fin J.k → ℤ) :=
  Value.pair J.equations (.pair J.rows (.pair (.fractions y) (.integerVector τ)))

private theorem solveCode {Ω : Type*} {E : Env Ω} {K : Ω → countingInterfaceValues_aux_job}
    {y : ∀ i, IP.Fractions (K i).n} {τ : ∀ i, Fin (K i).k → ℤ}
    (h : SP E (fun i ↦ (K i).request (y i) (τ i))) :
    SP E (fun i ↦ .pair (.bit true) (.fractions ((K i).x (y i) (τ i)))) := by
  have m : SP E (fun i ↦ .mat (overQ (K i).M)) := h.fst.fst.snd
  have indices : SP E (fun i ↦ .indices fun j ↦ ((K i).f j).val) := h.fst.snd.fst
  have t : SP E (fun i ↦ .integerVector (τ i)) := h.snd.snd.snd
  have hy : SP E (fun i ↦ .fractions (y i)) := h.snd.snd.fst
  have fac := factors hy
  have sy : SP E (fun i ↦ .integerMatrix (K i).sys) :=
    stackProgram (A:=fun i ↦ (K i).M) (C:=fun i ↦ (K i).U.submatrix (K i).I id) m
      ((countingInterfaceValues_aux_Ucode (J:=K) h.fst).pickRows (R:=fun i ↦ (K i).I) h.snd.fst)
  have b : SP E (fun i ↦ .integerVector ((K i).M *ᵥ clearVec (y i))) :=
    (m.mulVec (clearProgram hy)).congr fun i ↦ congrArg Value.rats (interfaceTableRule_aux_cast _ _)
  have v : SP E (fun i ↦ .integerVector ((factor (y i) : ℤ) • τ i)) := by
    refine t.len.vector fun _ f j ↦ ((fac.pull f).mulQ ((t.pull f).entry j)).congr ?_
    intro i
    simp
  have a := countingInterfaceValues_aux_fracCode (A:=fun i ↦ (K i).sys) (b:=fun i ↦ (K i).rhs (y i) (τ i))
    sy h.fst.fst.fst (appendProgram b v) fac (fun i ↦ positive _)
  exact (Run.yes E).both ((a.fst.vectorSelect indices).both (a.snd.vectorSelect indices))

end countingInterfaceValues_aux_job

/-! ### The finite interval product -/

private structure countingInterfaceValues_aux_box where
  J : countingInterfaceValues_aux_job
  y : IP.Fractions J.n
  l : J.S → ℤ
  u : J.S → ℤ

namespace countingInterfaceValues_aux_box

variable (i : countingInterfaceValues_aux_box)

private abbrev k := i.J.k

private def lo (j : Fin i.k) := ∑ a, min (i.J.A j a * i.l a) (i.J.A j a * i.u a)

private def hi (j : Fin i.k) := ∑ a, max (i.J.A j a * i.l a) (i.J.A j a * i.u a)

private def width (j : Fin i.k) := (Finset.Icc (i.lo j) (i.hi j)).card

private def ts := tuples i.J.S i.J.A i.l i.u

private abbrev num := i.ts.card

private theorem total : i.num = ∏ j, i.width j := Pi.card_Icc _ _

private theorem widthEq (j : Fin i.k) :
    (i.width j : ℤ) = i.hi j - i.lo j + 1 := by
  have h : i.lo j ≤ i.hi j := Finset.sum_le_sum fun _ _ ↦ min_le_max
  unfold width
  have := Int.card_Icc_of_le (i.lo j) (i.hi j) (by omega)
  omega

private theorem widthPos (j : Fin i.k) : 0 < i.width j := by
  have h : i.lo j ≤ i.hi j := Finset.sum_le_sum fun _ _ ↦ min_le_max
  have := i.widthEq j
  omega

private theorem widthLe (j : Fin i.k) : i.width j ≤ i.num := by
  rw [i.total]
  have e := Finset.prod_le_prod_of_subset_of_one_le₀ (f:=i.width)
    (Finset.subset_univ {j}) (fun _ _ ↦ Nat.zero_le _) (fun j _ _ ↦ i.widthPos j)
  simpa only [Finset.prod_singleton] using e

private def digit (a : Fin i.num) := interfaceTableRule_aux_digit i.width (Fin.cast i.total a)

private def tuple (a : Fin i.num) (j : Fin i.k) := i.lo j + ((i.digit a j).val : ℤ)

private theorem mem (a : Fin i.num) : i.tuple a ∈ i.ts := by
  apply Finset.mem_Icc.mpr
  constructor
  · intro j
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  · intro j
    change i.tuple a j ≤ i.hi j
    unfold tuple
    have := (i.digit a j).isLt
    have := i.widthEq j
    omega

private def order : Fin i.num ≃ ↥i.ts := by
  refine Equiv.ofBijective (fun j ↦ ⟨i.tuple j,i.mem j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [num]⟩)
  intro a b h
  have e : i.tuple a = i.tuple b := congrArg Subtype.val h
  have d : i.digit a = i.digit b := by
    funext j
    exact Fin.ext (Int.ofNat_injective (add_left_cancel (congrFun e j)))
  have h' := congrArg Fin.val ((interfaceTableRule_aux_digits i.width).injective d)
  exact Fin.ext h'

private def ends := Value.pair (.integerVector (i.l ∘ i.J.col)) (.integerVector (i.u ∘ i.J.col))

private def data := Value.pair i.J.equations (.pair (.fractions i.y) i.ends)

private def input := Value.pair (.rat 1) (.vec 1 fun _ ↦ i.data)

private def src := Value.pair i.J.rows (start i.data)

private def req (a : Fin i.num) := i.J.request i.y (i.tuple a)

private def requests := Value.vec i.num fun a ↦ start (i.req a)

private def reply (a : Fin i.num) := Value.pair (.bit true) (.fractions (i.J.x i.y (i.tuple a)))

private def dim := i.J.n + i.J.r + i.J.s

private def work := i.dim + i.num

private def bits := i.dim + i.input.width

end countingInterfaceValues_aux_box

/-! ### Converting between indices and rational registers

An interval cardinality can be as large as the number of requests. Count
up to it, keeping one unary index and one rational register in step. -/

section

variable {Ω : Type*} {N B m n : Ω → ℕ} {s : Ω → Value}

private theorem countingInterfaceValues_aux_while {v : Ω → ℕ → Value} (t : Time N m)
    (init : interfaceTableRule_aux_R N B s (fun i ↦ v i 0))
    (test : interfaceTableRule_aux_R (fun i : Steps (fun j ↦ m j + 1) ↦ N i.1) (fun i ↦ B i.1)
      (fun i ↦ v i.1 i.2.val) (fun i ↦ .bit (decide (i.2.val < m i.1))))
    (step : interfaceTableRule_aux_R (fun i : Steps m ↦ N i.1) (fun i ↦ B i.1)
      (fun i ↦ v i.1 i.2.val) (fun i ↦ v i.1 (i.2.val + 1))) :
    interfaceTableRule_aux_R N B s (fun i ↦ v i (m i)) := by
  obtain ⟨p,a,ep,ha⟩ := test
  obtain ⟨q,b,eq,hb⟩ := step
  let f (i : Steps m) : Steps (fun j ↦ m j + 1) := ⟨i.1,i.2.castSucc⟩
  let l (i) : Steps (fun j ↦ m j + 1) := ⟨i,Fin.last _⟩
  refine init.comp ⟨.whileLoop p q,_,?_,(((ha.pull f).join hb).many t).join (ha.pull l)⟩
  intro i
  refine Program.Exec.whileLoop (n:=m i) (y:=v i)
    (a:=fun j ↦ a (f ⟨i,j⟩)) (b:=fun j ↦ b ⟨i,j⟩) ?_ (fun j ↦ eq ⟨i,j⟩) ?_
  · intro j
    simpa [f,j.isLt] using ep (f ⟨i,j⟩)
  · simpa [l] using ep (l i)

private theorem countingInterfaceValues_aux_ratBound (w : Time B (fun i ↦ (Value.rat (m i)).width)) (h : ∀ i, n i ≤ m i) :
    interfaceTableRule_aux_S N B (fun i ↦ .rat (n i)) := by
  refine ⟨.const 1,w.mono fun i ↦ ?_⟩
  simp only [Value.width,RationalTape.ratSize,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size (h i)) _) _

private theorem countingInterfaceValues_aux_increment (u : interfaceTableRule_aux_R N B s (fun _ ↦ Seed.seed true))
    (a : interfaceTableRule_aux_R N B s (fun i ↦ .rat (m i))) :
    interfaceTableRule_aux_R N B s (fun i ↦ .rat (m i + 1 : ℕ)) := by
  refine u.small a (.const 1) fun E x ↦ ?_
  exact (x.addQ (Run.oneQ E)).congr fun _ ↦ by simp

private theorem countingInterfaceValues_aux_zero (u : interfaceTableRule_aux_R N B s (fun _ ↦ Seed.seed true)) :
    interfaceTableRule_aux_R N B s (fun _ ↦ .rat ((0 : ℕ) : ℚ)) :=
  u.small u (.const 4) fun E _ ↦ (Run.zeroQ E).congr fun _ ↦ by simp

private theorem countingInterfaceValues_aux_index (u : interfaceTableRule_aux_R N B s (fun _ ↦ Seed.seed true))
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .rat (m i))) (t : Time N m) :
    interfaceTableRule_aux_R N B s (fun i ↦ .idx (m i)) := by
  let v := fun i j ↦ start (.pair (.rat (m i)) (.pair (.idx j) (.rat j)))
  have size {k : Ω → ℕ} (hk : Time N k) (le : ∀ i, k i ≤ m i+1) :
      interfaceTableRule_aux_S (fun i : Steps k ↦ N i.1) (fun i ↦ B i.1) (fun i ↦ v i.1 i.2.val) :=
    (u.size.pull Sigma.fst).pair ((h.size.pull Sigma.fst).pair ((interfaceTableRule_aux_S.steps hk).pair
      (countingInterfaceValues_aux_ratBound (h.size.2.pull Sigma.fst) (fun i : Steps k ↦ by have := le i.1;omega))))
  have startV : interfaceTableRule_aux_R N B s (fun i ↦ v i 0) :=
    u.pair (h.pair ((u.fst.sub u.fst).pair (countingInterfaceValues_aux_zero u)))
  suffices a : interfaceTableRule_aux_R N B s (fun i ↦ v i (m i)) from a.snd.snd.fst
  refine countingInterfaceValues_aux_while t startV ?_ ?_
  · have a := interfaceTableRule_aux_arg (size (t.add (.const 1)) fun _ ↦ le_rfl)
    refine a.fst.small (a.snd.fst.pair a.snd.snd.snd) (.const 3) ?_
    intro E x
    refine (x.snd.ltQ x.fst).iff fun i ↦ ?_
    simp
  · have a := interfaceTableRule_aux_arg (size t fun _ ↦ by omega)
    exact a.fst.pair (a.snd.fst.pair ((a.snd.snd.fst.add a.fst.fst).pair
      (countingInterfaceValues_aux_increment a.fst a.snd.snd.snd)))

private theorem countingInterfaceValues_aux_register (u : interfaceTableRule_aux_R N B s (fun _ ↦ Seed.seed true))
    (h : interfaceTableRule_aux_R N B s (fun i ↦ .idx (n i))) (a : interfaceTableRule_aux_R N B s (fun i ↦ .rat (m i)))
    (le : ∀ i, n i ≤ m i) : interfaceTableRule_aux_R N B s (fun i ↦ .rat (n i)) := by
  refine h.loop (v:=fun _ j ↦ .rat j) (countingInterfaceValues_aux_zero u)
    (countingInterfaceValues_aux_ratBound (a.size.2.pull Sigma.fst) (fun i : Steps n ↦ i.2.isLt.le.trans (le i.1))) ?_
  intro w f j x
  exact countingInterfaceValues_aux_increment (u.lift (π:=Sigma.fst) f) x

end

namespace countingInterfaceValues_aux_box

private theorem totalTime : Time work num :=
  Small.base.mono fun _ ↦ Nat.le_add_left _ _

private theorem param {b : countingInterfaceValues_aux_box → ℕ} (h : ∀ i, i.dim ≤ b i) :
    Time b (fun i ↦ i.J.n) ∧ Time b (fun i ↦ i.J.m) ∧ Time b (fun i ↦ i.J.r) ∧
    Time b (fun i ↦ i.J.s) ∧ Time b k := by
  have w (i) := h i
  unfold dim at w
  refine ⟨Small.base.mono fun i ↦ by have := w i; omega,
    Small.base.mono fun i ↦ i.J.m_le.trans (by have := w i;omega),
    Small.base.mono fun i ↦ by have := w i;omega,
    Small.base.mono fun i ↦ by have := w i;omega,
    Small.base.mono fun i ↦ i.J.k_le.trans (by have := w i;omega)⟩

private theorem words {b : countingInterfaceValues_aux_box → ℕ} (h : ∀ i, i.dim ≤ b i) :
    Time b (fun i ↦ i.J.equations.words) ∧ Time b (fun i ↦ i.data.words) ∧
    Time b (fun i ↦ i.J.rows.words) ∧
    Time (fun i : Steps num ↦ b i.1) (fun i ↦ (i.1.req i.2).words) := by
  obtain ⟨n,m,r,s,k⟩ := param h
  have eq : Time b (fun i ↦ i.J.equations.words) :=
    WordCost.pair (WordCost.pair (n.add (.const 1)) (WordCost.vec r (WordCost.vec (n.pull Sigma.fst)
      (.const 1)))) (WordCost.pair (WordCost.vec m (WordCost.index (n.pull Sigma.fst)))
        (WordCost.vec s (WordCost.vec (m.pull Sigma.fst) (.const 1))))
  have rows : Time b (fun i ↦ i.J.rows.words) :=
    WordCost.vec k (WordCost.index (s.pull Sigma.fst))
  have data : Time b (fun i ↦ i.data.words) :=
    WordCost.pair eq (WordCost.pair (WordCost.fractions n)
      (WordCost.pair (WordCost.vec m (.const 1)) (WordCost.vec m (.const 1))))
  exact ⟨eq,data,rows,WordCost.pair (eq.pull Sigma.fst) (WordCost.pair (rows.pull Sigma.fst)
    (WordCost.pair (WordCost.fractions (n.pull Sigma.fst))
      (WordCost.vec (k.pull Sigma.fst) (.const 1))))⟩

private theorem workLe (i : countingInterfaceValues_aux_box) : i.dim ≤ i.work := Nat.le_add_right ..

private theorem bitsLe (i : countingInterfaceValues_aux_box) : i.dim ≤ i.bits := Nat.le_add_right ..

private theorem seedSize : interfaceTableRule_aux_S work bits (fun _ ↦ Seed.seed true) := ⟨.const 4,.const _⟩

private theorem dataSize : interfaceTableRule_aux_S work bits data := by
  refine ⟨(words workLe).2.1,Small.base.mono fun i ↦ ?_⟩
  refine le_trans ?_ (Nat.le_add_left i.input.width i.dim)
  change _ ≤ max _ (Finset.univ.sup fun _ : Fin 1 ↦ i.data.width)
  exact le_trans (Finset.le_sup (f:=fun _ : Fin 1 ↦ i.data.width) (Finset.mem_univ 0)) (le_max_right ..)

private theorem pick : interfaceTableRule_aux_R work bits (fun i ↦ start i.J.equations) (fun i ↦ i.J.rows) :=
  interfaceTableRule_aux_sim (words workLe).1 (words bitsLe).1 dataSize.fst Small.base
    (countingInterfaceValues_aux_pickCode (J:=fun i : countingInterfaceValues_aux_box ↦ i.J) (Run.arg _))

private theorem srcSize : interfaceTableRule_aux_S work bits src := pick.size.pair (seedSize.pair dataSize)

private theorem srcWords : Time bits (fun i ↦ i.src.words) :=
  WordCost.pair (words bitsLe).2.2.1 (WordCost.pair (.const 4) (words bitsLe).2.1)

private def limits (i : countingInterfaceValues_aux_box) := Value.pair (.integerVector i.lo) (.rats fun j ↦ i.width j)

private theorem limitsCode {E : Env countingInterfaceValues_aux_box} (a : SP E src) : SP E limits := by
  have p : SP E (fun i ↦ .mat (overQ i.J.C)) := a.snd.snd.fst.snd.snd
  have rows := p.pickRows (r:=k) (R:=fun i j ↦ i.J.I j) a.fst
  have l : SP E (fun i ↦ .integerVector (i.l ∘ i.J.col)) := a.snd.snd.snd.snd.fst
  have u : SP E (fun i ↦ .integerVector (i.u ∘ i.J.col)) := a.snd.snd.snd.snd.snd
  have lower : SP E (fun i ↦ .integerVector i.lo) := by
    refine rows.len.vector fun W f j ↦ ?_
    have row := (rows.pull f).line j
    have h : SP W (fun i ↦ .rat (∑ z : Fin i.1.J.m, min
        ((i.1.J.A i.2 (i.1.J.col z) : ℚ) * i.1.l (i.1.J.col z))
        ((i.1.J.A i.2 (i.1.J.col z) : ℚ) * i.1.u (i.1.J.col z)))) := by
      refine row.len.sumQ fun _ g z ↦ ?_
      have c := (row.pull g).entry z
      exact (c.mulQ (((l.pull f).pull g).entry z)).minQ (c.mulQ (((u.pull f).pull g).entry z))
    refine h.congr fun i ↦ congrArg Value.rat ?_
    simp only [lo,Int.cast_sum,Int.cast_min,Int.cast_mul]
    exact Fintype.sum_equiv i.1.J.col _ _ fun _ ↦ rfl
  have upper : SP E (fun i ↦ .integerVector i.hi) := by
    refine rows.len.vector fun W f j ↦ ?_
    have row := (rows.pull f).line j
    have h : SP W (fun i ↦ .rat (∑ z : Fin i.1.J.m, max
        ((i.1.J.A i.2 (i.1.J.col z) : ℚ) * i.1.l (i.1.J.col z))
        ((i.1.J.A i.2 (i.1.J.col z) : ℚ) * i.1.u (i.1.J.col z)))) := by
      refine row.len.sumQ fun _ g z ↦ ?_
      have c := (row.pull g).entry z
      exact (c.mulQ (((l.pull f).pull g).entry z)).maxQ (c.mulQ (((u.pull f).pull g).entry z))
    refine h.congr fun i ↦ congrArg Value.rat ?_
    simp only [hi,Int.cast_sum,Int.cast_max,Int.cast_mul]
    exact Fintype.sum_equiv i.1.J.col _ _ fun _ ↦ rfl
  refine lower.both (lower.len.vector fun W f j ↦ ?_)
  refine ((((upper.pull f).entry j).subQ ((lower.pull f).entry j)).addQ (Run.oneQ W)).congr fun i ↦ ?_
  exact congrArg Value.rat (by exact_mod_cast (i.1.widthEq i.2).symm)

private theorem getLimits : interfaceTableRule_aux_R work bits src limits :=
  (interfaceTableRule_aux_arg srcSize).snd.fst.small (interfaceTableRule_aux_arg srcSize) srcWords fun _ ↦ limitsCode

end countingInterfaceValues_aux_box

namespace countingInterfaceValues_aux_box

private theorem lengths : interfaceTableRule_aux_R work bits src (fun i ↦ .indices i.width) := by
  have a := getLimits.snd
  refine a.len.vec fun _ f j ↦ ?_
  exact countingInterfaceValues_aux_index ((interfaceTableRule_aux_arg srcSize).snd.fst.lift (π:=Sigma.fst) f)
    ((a.lift (π:=Sigma.fst) f).get (j:=fun i : Steps k ↦ i.2) j)
    ((totalTime.pull Sigma.fst).mono fun i : Steps k ↦ i.1.widthLe i.2)

private theorem prodTime : Time work (fun i ↦ ∏ j, i.width j) :=
  totalTime.mono fun i ↦ i.total.ge

private theorem number : interfaceTableRule_aux_R work bits src (fun i ↦ .idx i.num) :=
  ((interfaceTableRule_aux_arg srcSize).snd.fst.fst.product lengths lengths.len (fun _ ↦ le_rfl)
    prodTime (fun i ↦ interfaceTableRule_aux_prefixLe _ i.widthPos)).congr fun i ↦ congrArg Value.idx
      ((interfaceTableRule_aux_full _).trans i.total.symm)

private abbrev idx := Steps num

private abbrev N (a : idx) := a.1.work

private abbrev B (a : idx) := a.1.bits

private abbrev inputAt (a : idx) := Value.pair a.1.src (.idx a.2.val)

private abbrev field := Steps (fun a : idx ↦ a.1.k)

private theorem tuplesCode : interfaceTableRule_aux_R N B inputAt (fun i ↦ .integerVector (i.1.tuple i.2)) := by
  have arg := interfaceTableRule_aux_arg ((srcSize.pull (@Sigma.fst countingInterfaceValues_aux_box (fun i ↦ Fin i.num))).pair
    (interfaceTableRule_aux_S.steps totalTime))
  have w := arg.fst.comp (lengths.pull Sigma.fst)
  have u := arg.fst.snd.fst
  have data := arg.fst.comp (getLimits.pull Sigma.fst)
  refine w.len.vec fun x f j ↦ ?_
  have unit := u.lift (π:=Sigma.fst) f
  have dig : interfaceTableRule_aux_R (fun i : field ↦ N i.1) (fun i ↦ B i.1) x
      (fun i ↦ .idx (i.1.1.digit i.1.2 i.2).val) :=
    interfaceTableRule_aux_R.digit (a:=fun i : field ↦ i.1.1.width)
      (v:=fun i ↦ Fin.cast i.1.1.total i.1.2) (j:=fun i ↦ i.2)
      unit.fst (w.lift (π:=Sigma.fst) f) (arg.snd.lift (π:=Sigma.fst) f) j
      (prodTime.pull fun i : field ↦ i.1.1)
  have l := (data.fst.lift (π:=Sigma.fst) f).get (j:=fun i : field ↦ i.2) j
  have d := (data.snd.lift (π:=Sigma.fst) f).get (j:=fun i : field ↦ i.2) j
  have r := countingInterfaceValues_aux_register unit dig d (fun i ↦ (i.1.1.digit i.1.2 i.2).isLt.le)
  refine unit.small (l.pair r) (.const 3) fun E z ↦ ?_
  exact (z.fst.addQ z.snd).congr fun _ ↦ by simp [tuple]

private theorem enumerate : interfaceTableRule_aux_R work bits src requests := by
  refine number.vec fun x f j ↦ ?_
  have a := f.snd
  exact a.fst.pair (a.snd.fst.pair (f.fst.pair (a.snd.snd.fst.pair
    ((f.pair j).comp tuplesCode))))

private theorem reqSize : interfaceTableRule_aux_S N B (fun i ↦ start (i.1.req i.2)) :=
  ⟨WordCost.pair (.const 4) (words workLe).2.2.2,
    (enumerate.size.2.pull Sigma.fst).mono fun i : idx ↦
      Finset.le_sup (f:=fun j ↦ (start (i.1.req j)).width) (Finset.mem_univ i.2)⟩

private theorem solver : interfaceTableRule_aux_R N B (fun i ↦ start (i.1.req i.2)) (fun i ↦ i.1.reply i.2) :=
  interfaceTableRule_aux_sim (words workLe).2.2.2 (words bitsLe).2.2.2 reqSize.snd Small.base
    (countingInterfaceValues_aux_job.solveCode (K:=fun i : idx ↦ i.1.J) (y:=fun i ↦ i.1.y) (τ:=fun i ↦ i.1.tuple i.2)
      (Run.arg _))

end countingInterfaceValues_aux_box

/-! ### Charging the initial unpacking, row selection and batch of solves -/

namespace countingInterfaceValues_aux_box

private def unpack : Program :=
  let len := Code.comp (.prim .snd) (.prim .len)
  let zero := Code.comp (.pair len len) (.prim .sub)
  let entry := Code.comp (.pair (.prim .snd) zero) (.prim .get)
  .code (.rational (.pair (.pair len (.prim .fst)) entry))

private theorem setup : ∃ a, (∀ i : countingInterfaceValues_aux_box, unpack.Exec i.input (a i) (start i.data)) ∧
    interfaceTableRule_aux_Fit work bits a := by
  have h : interfaceTableRule_aux_S work bits input := by
    refine ⟨WordCost.pair (.const 1) (WordCost.vec (.const 1) (dataSize.1.pull Sigma.fst)),
      Small.base.mono fun i ↦ Nat.le_add_left _ _⟩
  have one := seedSize.fst
  have zero : interfaceTableRule_aux_S work bits (fun _ ↦ .idx 0) := .idx (.const 0)
  have snd := interfaceTableRule_aux_Fit.step h h.snd
  have len := snd.join (interfaceTableRule_aux_Fit.step h.snd one)
  have unit := len.pair (interfaceTableRule_aux_Fit.step h h.fst) one h.fst
  have z := (len.pair len one one).join (interfaceTableRule_aux_Fit.step (one.pair one) zero)
  have ent := (snd.pair z h.snd zero).join (interfaceTableRule_aux_Fit.step (h.snd.pair zero) dataSize)
  refine ⟨_,fun i ↦ ?_,unit.pair ent seedSize dataSize⟩
  exact .code (.rational (.pair (.pair (.comp (.prim rfl) (.prim rfl)) (.prim rfl))
    (.comp (.pair (.prim rfl) (.comp (.pair (.comp (.prim rfl) (.prim rfl))
      (.comp (.prim rfl) (.prim rfl))) (.prim rfl))) (.prim rfl))))

private theorem select : ∃ p a, (∀ i : countingInterfaceValues_aux_box, (selectRows p).Exec (start i.data) (a i) i.src) ∧
    interfaceTableRule_aux_Fit work bits a := by
  have rows := pick.size
  obtain ⟨p,a,h,fit⟩ := pick
  have s := seedSize.pair dataSize
  have fst := interfaceTableRule_aux_Fit.step s seedSize
  have snd := interfaceTableRule_aux_Fit.step s dataSize
  have load := fst.pair (snd.join (interfaceTableRule_aux_Fit.step dataSize dataSize.fst)) seedSize dataSize.fst
  have copy := fst.pair snd seedSize dataSize
  refine ⟨p,_,fun i ↦ ?_,(load.join fit).pair copy rows s⟩
  exact .pair (.comp (.code (.rational (.pair (.prim rfl) (.comp (.prim rfl) (.prim rfl))))) (h i))
    (.code (.rational (.pair (.prim rfl) (.prim rfl))))

private def batch (solve : Program) : Program :=
  .tab (.code (.rational (.prim .len))) (.comp (.code (.rational (.prim .get))) solve)

private theorem solves : ∃ p a, (∀ i : countingInterfaceValues_aux_box, (batch p).Exec i.requests (a i) (.vec i.num i.reply)) ∧
    interfaceTableRule_aux_Fit work bits a := by
  obtain ⟨p,a,h,fit⟩ := solver
  have s := enumerate.size
  have len := interfaceTableRule_aux_Fit.step s (interfaceTableRule_aux_S.idx totalTime)
  have get := interfaceTableRule_aux_Fit.step ((s.pull (@Sigma.fst countingInterfaceValues_aux_box (fun i ↦ Fin i.num))).pair
    (interfaceTableRule_aux_S.steps totalTime)) reqSize
  refine ⟨p,_,fun i ↦ ?_,len.join ((get.join fit).many totalTime)⟩
  refine .tab (.code (.rational (.prim rfl))) (fun j ↦ .comp (.code (.rational (.prim ?_))) (h ⟨i,j⟩))
  simp [requests,Prim.eval]

private theorem run : ∃ (p q r : Program) (d e : ℕ), ∀ (i : countingInterfaceValues_aux_box) (y₀ : i.J.E → ℚ),
    i.y.val = y₀ ∘ i.J.coord →
    ListingRun p q r d e i.J.Q i.J.P i.J.coord i.J.col i.J.I i.y i.l i.u i.ts
      (solutions i.J.L y₀ i.J.S i.J.A) := by
  obtain ⟨a,ha,fa⟩ := setup
  obtain ⟨p,b,hb,fb⟩ := select
  obtain ⟨q,c,hc,fc⟩ := enumerate
  obtain ⟨r,g,hg,fg⟩ := solves
  have cost := fa.join (fb.join (fc.join fg))
  obtain ⟨d,hd⟩ := cost.2.1.bound
  obtain ⟨e,he⟩ := cost.2.2.bound
  refine ⟨p,q,r,d,e,fun i y₀ hy ↦ ?_⟩
  refine ⟨i.order,i.reply,a i,b i,c i,g i,ha i,hb i,hc i,hg i,cost.1 i,hd i,he i,?_⟩
  exact fun j ↦ .inr ⟨_,rfl,i.J.solution i.y (i.tuple j) y₀ hy⟩

end countingInterfaceValues_aux_box

/-- Lemma 4.2 (Counting interface values). Select rows before the translate, entry bound or box.
The bound counts values and systems tried. At connectivity zero the empty tuple costs one solve.
The kernel on the projection is the section, so the rank equals the row count `conn L S`.
Every rational right-hand side is attained on the projected translate, ruling out failure.
Each solve gives a translate of the section in one fiber. Every fiber meeting the box in an
integral point occurs in full. Register lengths are polynomial in the original input length. -/
theorem countingInterfaceValues :
    ∃ (pick enumerate solve : Program) (d e : ℕ),
    ∀ {E : Type} [Fintype E] {n m r s : ℕ} (L : RationalSpace E)
      (Q : Matrix (Fin r) E ℤ) (S : Set E) (Q' : Matrix (Fin s) S ℤ)
      (coord : Fin n ≃ E) (col : Fin m ≃ S),
      kernel Q = L → r ≤ Fintype.card E → kernel Q' ⊓ proj L S = sect L S →
      ∃ I : Fin (conn L S) ↪ Fin s,
        let A := Q'.submatrix I id
        kernel A ⊓ proj L S = sect L S ∧
        ∀ (y₀ : E → ℚ) (cEq : ℝ), 0 ≤ cEq → (∀ i j, |(Q' i j : ℝ)| ≤ cEq) →
        ∀ (ℓ u : S → ℤ) (W : ℕ), ℓ ≤ u → (∀ i, u i - ℓ i ≤ (W : ℤ)) →
        let bound := (1 + Fintype.card E * cEq * W) ^ conn L S
        let values := Interface.values L y₀ S Q ℓ u
        let tuples := Interface.tuples S A ℓ u
        let systems := Interface.solutions L y₀ S A
        values.Finite ∧ (values.ncard : ℝ) ≤ bound ∧ (tuples.card : ℝ) ≤ bound ∧
        (∀ τ ∈ tuples, (systems τ).Nonempty →
          ∃ x : S → ℚ, systems τ = {y | y - x ∈ sect L S} ∧
            ∃ ξ, systems τ ⊆ Interface.fiber L y₀ S Q ξ) ∧
        (∀ ξ ∈ values, ∃ τ ∈ tuples,
          systems τ = Interface.fiber L y₀ S Q (fun i ↦ (ξ i : ℚ))) ∧
        ∀ y : IP.Fractions n, y.val = y₀ ∘ coord →
          Interface.ListingRun pick enumerate solve d e Q Q' coord col I y ℓ u tuples systems := by
  obtain ⟨p,q,solve,d,e,run⟩ := countingInterfaceValues_aux_box.run
  refine ⟨p,q,solve,d,e,?_⟩
  intro E fin n m r s L Q S Q' coord col hQ _ hker
  let J : countingInterfaceValues_aux_job := ⟨E,n,m,r,s,L,S,Q,Q',coord,col,hQ,hker⟩
  refine ⟨J.I,J.selectedKernel,?_⟩
  intro y₀ cEq hc ha ℓ u W hl hw
  obtain ⟨a,b,c,g,h⟩ := countingInterfaceValues_aux_given L y₀ Q hQ S Q' cEq hc ha J.I J.selectedKernel ℓ u W hl hw
  exact ⟨a,b,c,g,h,fun y hy ↦ run ⟨J,y,ℓ,u⟩ y₀ hy⟩

end GroupOptimization.DeltaModularIP
end
