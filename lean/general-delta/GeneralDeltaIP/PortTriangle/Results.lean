import GeneralDeltaChallenges.PortTriangle
import GeneralDeltaIP.PortTU.Results

/-! # Reading the three channels of a triangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Matrix Function Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {r : ℕ}

private theorem mem_append (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ) (x : ι → ℚ) :
    x ∈ dual (Cap.rowSpace (append T a)) ↔
      x ∈ dual (Cap.rowSpace T) ∧ observe a x = 0 := by
  simp only [Cap.dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
  have top : ((append T a).map (Int.castRingHom ℚ) *ᵥ x) 0 = observe a x := rfl
  have rest (i : Fin r) : ((append T a).map (Int.castRingHom ℚ) *ᵥ x) i.succ =
      (T.map (Int.castRingHom ℚ) *ᵥ x) i := rfl
  constructor
  · intro h
    exact ⟨funext fun i ↦ (rest i).symm.trans (congrFun h _),top.symm.trans (congrFun h _)⟩
  rintro ⟨h,e⟩
  funext i
  cases i using Fin.cases with
  | zero => exact top.trans e
  | succ i => exact (rest i).trans (congrFun h i)

theorem readPair : ReadPair := by
  intro ι _ r T a b
  ext x
  simp only [twin,mem_append,silent,Submodule.mem_inf,LinearMap.mem_ker]
  tauto

/-- Keep the first and third port columns. The two slack coordinates
are then forced to be the negative difference and the negative second reading. -/
private def two (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ) :=
  twin (T.fromCols (0 : Matrix (Fin r) (Fin 2) ℤ))
    (Sum.elim a ![1,1]) (Sum.elim b ![0,1])

omit [Fintype ι] in
private theorem two_tu {T : Matrix (Fin r) ι ℤ} {a b : ι → ℤ}
    (tu : (layout T a b).IsTotallyUnimodular) : (two T a b).IsTotallyUnimodular := by
  have eq : two T a b = (layout T a b).submatrix id (Sum.map id ![0,2]) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j with
      | inl j => rfl
      | inr j => fin_cases j <;> rfl
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        cases j with
        | inl j => rfl
        | inr j => fin_cases j <;> rfl
      | succ i => cases j <;> rfl
  rw [eq]
  exact tu.submatrix _ _

private theorem mem_two (T : Matrix (Fin r) ι ℤ) (a b : ι → ℤ) (z : ι ⊕ Fin 2 → ℚ) :
    z ∈ dual (Cap.rowSpace (two T a b)) ↔
      z ∘ Sum.inl ∈ dual (Cap.rowSpace T) ∧
      z (.inr 0) = -(observe a - observe b) (z ∘ Sum.inl) ∧
      z (.inr 1) = -observe b (z ∘ Sum.inl) := by
  have base : z ∈ dual (Cap.rowSpace (T.fromCols (0 : Matrix (Fin r) (Fin 2) ℤ))) ↔
      z ∘ Sum.inl ∈ dual (Cap.rowSpace T) := by
    simp [Cap.dual_rowSpace,funext_iff,mulVec,dotProduct,Fintype.sum_sum_type]
  have left : observe (Sum.elim a ![1,1]) z =
      observe a (z ∘ Sum.inl) + (z (.inr 0) + z (.inr 1)) := by
    simp [observe,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  have right : observe (Sum.elim b ![0,1]) z =
      observe b (z ∘ Sum.inl) + z (.inr 1) := by
    simp [observe,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  rw [two,twin,mem_append,mem_append,base,left,right,LinearMap.sub_apply]
  constructor
  · rintro ⟨⟨h,e⟩,f⟩
    exact ⟨h,by linarith,by linarith⟩
  rintro ⟨h,e,f⟩
  exact ⟨⟨h,by linarith⟩,by linarith⟩

private theorem difference {T : Matrix (Fin r) ι ℤ} {a b : ι → ℤ}
    (tu : (layout T a b).IsTotallyUnimodular) :
    channel (dual (Cap.rowSpace T)) (observe a - observe b) := by
  intro x hx i hi
  by_cases hz : (observe a - observe b) x = 0
  · exact .inl hz
  let z : ι ⊕ Fin 2 → ℚ := Sum.elim x ![-(observe a - observe b) x,-observe b x]
  have lifted : atom (dual (Cap.rowSpace (two T a b))) z := by
    refine ⟨(mem_two T a b z).mpr ⟨hx.1,rfl,rfl⟩,fun h ↦ hi (congrFun h (.inl i)),?_⟩
    intro w hw sub
    obtain ⟨mem,e,f⟩ := (mem_two T a b w).mp hw
    obtain ⟨c,hc⟩ := hx.2.2 _ mem fun k hk ↦ sub (show Sum.inl k ∈ support w from hk)
    refine ⟨c,?_⟩
    funext k
    cases k with
    | inl j => exact congrFun hc j
    | inr j =>
      rw [hc,map_smul,← smul_neg] at e f
      fin_cases j
      · exact e
      · exact f
  have e := uniformTU _ (two_tu tu) z lifted (.inr 0) (.inl i) (neg_ne_zero.mpr hz) hi
  exact .inr ((abs_neg _).symm.trans e)

theorem readTriangle : ReadTriangle := by
  intro ι _ r T a b tu
  refine ⟨channelTU T a ?_,channelTU T b ?_,difference tu⟩
  · let f : Fin (r+1) → Fin (r+2) := Fin.cons 0 fun i ↦ i.succ.succ
    have h : append T a = (layout T a b).submatrix f Sum.inl := by
      ext i j
      cases i using Fin.cases <;> rfl
    rw [h]
    exact tu.submatrix _ _
  exact tu.submatrix Fin.succ Sum.inl

end GroupOptimization.GeneralDeltaIP.PortSign
