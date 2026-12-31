import GeneralDeltaChallenges.PortConnected
import GeneralDeltaIP.Cap.Duality

/-! # Indicator stability on private identity charts and signed copies -/

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Matrix Binary
open scoped Classical

private theorem indicator_dual {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)}
    {S : Set ι} (closed : ∀ z ∈ U, S.indicator z ∈ U) (x) (hx : x ∈ dual U) :
    S.indicator x ∈ dual U := by
  refine mem_dual.mpr fun z hz ↦ ?_
  rw [← mem_dual.mp hx _ (closed z hz)]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi]

private theorem vanishes {ι : Type} {p : ℕ} {T : Matrix (Fin p) ι ℤ} {J : Fin p → ι}
    (pivot : T.submatrix id J = 1) {x : ι → ℚ} (mem : x ∈ Cap.rowSpace T)
    (zero : ∀ i, x (J i) = 0) : x = 0 := by
  rw [Cap.rowSpace_eq_range] at mem
  obtain ⟨c,rfl⟩ := mem
  have col (i j) : T i (J j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) pivot
  have eq : c = 0 := by
    funext j
    simpa [vecMul,dotProduct,col] using zero j
  rw [eq,map_zero]

theorem chartLinked : ChartLinked := by
  intro ι _ p T J pivot
  constructor
  · intro link S rule
    apply link
    rw [Cap.dual_rowSpace]
    intro x hx
    rw [LinearMap.mem_ker,mulVecLin_apply] at hx ⊢
    funext i
    by_cases hi : J i ∈ S
    · rw [← hx]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : T i j = 0
        · simp [h]
        rw [Set.indicator_of_mem ((rule i j h).mp hi)]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : T i j = 0
    · simp [h]
    rw [Set.indicator_of_notMem fun hj ↦ hi ((rule i j h).mpr hj),mul_zero]
  intro span S cut
  apply span S
  intro i j nz
  let x : ι → ℚ := fun k ↦ T i k
  have mem : x ∈ Cap.rowSpace T := Submodule.subset_span ⟨i,rfl⟩
  have onS : S.indicator x ∈ Cap.rowSpace T := by
    rw [← dual_dual (Cap.rowSpace T)] at mem ⊢
    exact indicator_dual cut _ mem
  have row (k) (ne : k ≠ i) : x (J k) = 0 := by
    have eq : T i (J k) = 0 := by
      simpa [Matrix.one_apply,ne.symm] using congrArg (fun M ↦ M i k) pivot
    simp [x,eq]
  have nonzero : x j ≠ 0 := Int.cast_ne_zero.mpr nz
  constructor
  · intro hi
    have eq : x - S.indicator x = 0 := by
      refine vanishes pivot ((Cap.rowSpace T).sub_mem mem onS) fun k ↦ ?_
      by_cases e : k = i
      · simp [e,hi]
      by_cases h : J k ∈ S <;> simp [h,row k e]
    by_contra hj
    exact nonzero (by simpa [hj] using congrFun eq j)
  intro hj
  by_contra hi
  have eq : S.indicator x = 0 := by
    refine vanishes pivot onS fun k ↦ ?_
    by_cases e : k = i
    · simp [e,hi]
    by_cases h : J k ∈ S <;> simp [h,row k e]
  exact nonzero (by simpa [hj] using congrFun eq j)

private theorem flip_invol {ι : Type} (X : Set ι) (x : ι → ℚ) : flip X (flip X x) = x := by
  funext j
  by_cases hj : j ∈ X <;> simp [flip,hj]

private theorem linked_of_match {ι : Type} [Fintype ι] {K R : Submodule ℚ (ι → ℚ)}
    {X : Set ι} (h : Matches X K R) (link : linked R) : linked K := by
  intro S cut
  apply link
  intro x hx
  have y := cut (flip X x) ((h _).mpr (by rwa [flip_invol]))
  have eq : flip X (S.indicator (flip X x)) = S.indicator x := by
    funext j
    by_cases a : j ∈ X <;> by_cases b : j ∈ S <;> simp [a,b,flip]
  exact eq ▸ (h _).mp y

theorem linkSigns : LinkSigns := by
  intro ι _ K R X h
  refine ⟨linked_of_match (X := X) ?_,linked_of_match h⟩
  intro x
  rw [h,flip_invol]

end GroupOptimization.GeneralDeltaIP.PortSign
