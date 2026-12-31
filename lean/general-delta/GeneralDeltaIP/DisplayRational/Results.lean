import GeneralDeltaChallenges.DisplaySegment
import GeneralDeltaIP.Pivot.Program
import GeneralDeltaIP.Binary.Projection

/-! # Integral presentations for both kinds of segment

Select an independent family before taking equations. This allows a section
to be computed as a projection between two dualizations, with no input rank
condition. The pivot determinant stays in the arithmetic registers.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Matrix Module Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open Binary Replication
open scoped Classical

variable {r n : ℕ}

private def independent (H : Matrix (Fin r) (Fin n) ℤ) :=
  H.submatrix (Greedy.order (overQ H) ∅ rfl) id

private theorem sameRows (H : Matrix (Fin r) (Fin n) ℤ) :
    Cap.Presents (independent H) (Cap.rowSpace H) := by
  have li : LinearIndependent ℚ (overQ (independent H)).row :=
    (Greedy.order_spec (overQ H) ∅ rfl).2
  refine ⟨li,Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨Greedy.order (overQ H) ∅ rfl i,rfl⟩
  change finrank ℚ (Submodule.span ℚ (Set.range (overQ H).row)) ≤
    finrank ℚ (Submodule.span ℚ (Set.range (overQ (independent H)).row))
  rw [finrank_span_eq_card li,Fintype.card_fin,← rank_eq_finrank_span_row]

private def dualTask (H : Matrix (Fin r) (Fin n) ℤ) : Instance :=
  ⟨n,(overQ H).rank,(independent H)ᵀ,0,0⟩

private theorem full (H : Matrix (Fin r) (Fin n) ℤ) : ∃ D, (dualTask H).Promised D := by
  let I := dualTask H
  refine ⟨Finset.univ.sup (fun j : Fin I.n → Fin I.m ↦ (I.A.submatrix j id).det.natAbs),
    ?_,fun j ↦ Finset.le_sup (f := fun j ↦ (I.A.submatrix j id).det.natAbs)
      (Finset.mem_univ j)⟩
  change (overQ (independent H))ᵀ.rank = (overQ H).rank
  have li : LinearIndependent ℚ (overQ (independent H)).row := (sameRows H).1
  rw [rank_eq_finrank_span_cols,col_transpose,finrank_span_eq_card li,
    Fintype.card_fin]

private theorem kernel_eq (H : Matrix (Fin r) (Fin n) ℤ) :
    (dualTask H).kernel = dual (Cap.rowSpace H) := by
  rw [← (sameRows H).2,Cap.dual_rowSpace]
  rfl

section Code

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}

private theorem residual {I : Ω → Instance} {D : Ω → ℕ}
    (valid : ∀ i, (I i).Promised (D i))
    (data : SP E (fun i ↦ .mat (overQ (I i).A))) :
    SP E (fun i ↦ .mat (overQ (Pivot.K (valid i)))) := by
  have ids := data.greedyOrder data.len.empty (fun i ↦ (valid i).1)
  have block := data.pickRows ids
  have sel : SP E (fun i ↦ .mat (overQ (Pivot.selector (valid i)))) := by
    refine (data.len.identityMatrix.pickRows ids).congr fun i ↦ ?_
    apply congrArg Value.mat
    ext j k
    simp [Pivot.selector,Pivot.rows,overQ,Matrix.one_apply]
  have inv := block.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (Pivot.nonsingular (valid i)))
  have diag := data.len.identityMatrix.matrixScale inv.fst
  have prod := (data.matrixMul inv.snd block.len).matrixMul sel data.len
  refine Run.congr (x := fun i ↦ Value.mat
    (((Pivot.block (valid i)).det.natAbs : ℚ) • (1 : Mat ℚ (I i).m (I i).m) -
      overQ (I i).A * overQ (IP.Lattice.numerator (Pivot.block (valid i))) *
        overQ (Pivot.selector (valid i)))) ?_ fun i ↦ congrArg Value.mat (Pivot.cast_K (valid i)).symm
  refine data.len.vec fun _ l hi ↦ (data.len.pull l).vector fun _ t hj ↦ ?_
  exact ((((diag.pull l).line hi).pull t).entry hj).subQ
    ((((prod.pull l).line hi).pull t).entry hj)

private theorem dualInput (data : SP E (fun i ↦ OddPivot.input (H i))) :
    ∃ K : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ,
      SP E (fun i ↦ OddPivot.input (K i)) ∧
      ∀ i, Cap.rowSpace (K i) = dual (Cap.rowSpace (H i)) := by
  choose D valid using fun i ↦ full (H i)
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  have block := (mat.pickRows ids).transposed data.fst
  exact ⟨fun i ↦ Pivot.K (valid i),data.fst.both (residual valid block),
    fun i ↦ (Pivot.rowSpace_K (valid i)).trans (kernel_eq (H i))⟩

private theorem projectInput {X : ∀ i, Finset (Fin (n i))}
    (data : SP E (fun i ↦ OddPivot.input (H i))) (mask : SP E (fun i ↦ .mask (X i))) :
    ∃ B : ∀ i, Matrix (Fin (r i)) (Fin (X i).card) ℤ,
      SP E (fun i ↦ OddPivot.input (B i)) ∧
      ∀ i, Cap.rowSpace (B i) = segment (Cap.rowSpace (H i)) (X i) false := by
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  have ids := mask.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
  refine ⟨fun i ↦ (H i).submatrix id ((X i).orderEmbOfFin rfl),
    mask.card.both (mat.pickColumns ids),fun i ↦ ?_⟩
  change _ = copies (project (Cap.rowSpace (H i)) (↑(X i))) ((X i).orderIsoOfFin rfl)
  rw [copies,project,Cap.rowSpace,Cap.rowSpace,Submodule.map_span,← Set.range_comp,
    Submodule.map_span,← Set.range_comp]
  rfl

end Code

private theorem dual_copies {E F : Type} [Fintype E] [Fintype F]
    (U : Submodule ℚ (F → ℚ)) (e : E ≃ F) :
    dual (copies U e) = copies (dual U) e := by
  have dot (x y : F → ℚ) : read ℚ e x ⬝ᵥ read ℚ e y = x ⬝ᵥ y :=
    e.sum_comp (fun i ↦ x i * y i)
  ext z
  constructor
  · intro hz
    have eq : read ℚ e (z ∘ e.symm) = z := funext fun i ↦ congrArg z (e.symm_apply_apply i)
    refine ⟨_,mem_dual.mpr ?_,eq⟩
    intro x hx
    rw [← dot,eq]
    exact mem_dual.mp hz _ ⟨x,hx,rfl⟩
  rintro ⟨y,hy,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (dot x y).trans (mem_dual.mp hy x hx)

private theorem section_eq (U : Submodule ℚ (Fin n → ℚ)) (X : Finset (Fin n)) :
    dual (segment (dual U) X false) = segment U X true := by
  change dual (copies (project (dual U) (↑X)) (X.orderIsoOfFin rfl).toEquiv) = _
  rw [dual_copies,dual_project,dual_dual]
  rfl

theorem rationalSegment : RationalSegment := by
  intro p Ω E n r H X data mask
  cases p
  · exact ⟨r,projectInput (H := H) data mask⟩
  obtain ⟨K,k,ke⟩ := dualInput (H := H) data
  obtain ⟨T,t,te⟩ := projectInput (H := K) k mask
  obtain ⟨B,b,be⟩ := dualInput (H := T) t
  exact ⟨_,B,b,fun i ↦ by rw [be,te,ke,section_eq]⟩

end GroupOptimization.GeneralDeltaIP.DisplayTree
