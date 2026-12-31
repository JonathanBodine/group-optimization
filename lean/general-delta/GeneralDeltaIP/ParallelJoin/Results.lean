import GeneralDeltaChallenges.ParallelJoin
import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Cap.Presentation
import GeneralDeltaIP.Sum.Basic
import GeneralDeltaIP.ThinTransport.Results

/-! # Recovering the two families from a display join

Masking a row to one shore preserves the assembled equation space.
Restricting columns reads each projection in its original increasing order.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Binary DisplayTree Gain Matrix Replication

variable {n h : ℕ} {T : Matrix (Fin h) (Fin n) ℤ}

private theorem projections (S : Set (Fin n)) (U : Submodule ℚ (S → ℚ))
    (W : Submodule ℚ (↥(Sᶜ) → ℚ)) :
    project (cutSum S U W) S = U ∧ project (cutSum S U W) Sᶜ = W := by
  constructor
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem_cutSum.mp hy).1
    intro hx
    obtain ⟨y,hz,he⟩ := exists_zero_extension S x
    refine mem_project.mpr ⟨y,mem_cutSum.mpr ⟨?_,?_⟩,he⟩
    · rwa [he]
    rw [hz]
    exact W.zero_mem
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_cutSum.mp hy).2
  intro hx
  obtain ⟨y,hz,he⟩ := exists_zero_extension Sᶜ x
  rw [compl_compl] at hz
  refine mem_project.mpr ⟨y,mem_cutSum.mpr ⟨?_,?_⟩,he⟩
  · rw [hz]
    exact U.zero_mem
  rwa [he]

private theorem separable (X : Finset (Fin n)) {U : Submodule ℚ (↥X → ℚ)}
    {W : Submodule ℚ (↥((↑X : Set (Fin n))ᶜ) → ℚ)}
    (eq : Cap.rowSpace T = cutSum (↑X) U W) : Flow.Separable T X := by
  let A := Matrix.of fun i j ↦ if j ∈ X then T i j else 0
  have sub : Cap.rowSpace A ≤ Cap.rowSpace T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have row : (fun j ↦ (T i j : ℚ)) ∈ Cap.rowSpace T := Submodule.subset_span ⟨i,rfl⟩
    rw [eq] at row ⊢
    refine mem_cutSum.mpr ⟨?_,?_⟩
    · convert (mem_cutSum.mp row).1 using 1
      funext j
      change (A i j.val : ℚ) = (T i j.val : ℚ)
      simp [A,show j.val ∈ X from j.property]
    convert W.zero_mem using 1
    funext j
    simp [A,show j.val ∉ X from j.property]
  intro x hx
  refine Eq.trans ?_ (real_kernel_mono sub hx)
  funext i
  simp only [mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ X <;> simp [A,realMatrix,hj]

private theorem ordered (B : Finset (Fin n)) (S : Set (Fin n)) (e : Fin B.card ≃ S)
    (order : (B.orderEmbOfFin rfl : Fin B.card → Fin n) = Subtype.val ∘ e)
    (U : Rational B.card) (eq : project (Cap.rowSpace T) S = copies U e.symm) :
    Cap.rowSpace (restrictCols B T) = U := by
  have read : Cap.rowSpace (restrictCols B T) =
      copies (Cap.rowSpace T) (B.orderEmbOfFin rfl) := span_read _ _
  rw [read,order,← copies_comp]
  change copies (project (Cap.rowSpace T) S) e = U
  rw [eq]
  exact copies_leftInverse U e.symm_apply_apply

theorem parallelJoin : ParallelJoin := by
  intro P Q n X V Y left right
  obtain ⟨T,_,eq⟩ := Cap.exists_presentation (DisplayTree.assemble X V Y)
  obtain ⟨inside,out⟩ := projections (↑X : Set (Fin n))
    (copies V (X.orderIsoOfFin rfl).symm) (copies Y (outside X).symm)
  refine ⟨_,T,eq,X,separable X eq,?_,?_⟩
  · rw [Fits,ordered (T := T) X (↑X) (X.orderIsoOfFin rfl).toEquiv rfl V
      (by rw [eq]; exact inside)]
    exact left
  change Fits Q (restrictCols Xᶜ T)
  rw [Fits,ordered (T := T) Xᶜ (↑X : Set (Fin n))ᶜ (outside X) rfl Y (by rw [eq]; exact out)]
  exact right

end GroupOptimization.GeneralDeltaIP.Terminals
