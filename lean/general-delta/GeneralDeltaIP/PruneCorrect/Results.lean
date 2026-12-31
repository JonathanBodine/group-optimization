import GeneralDeltaIP.PruneCorrect.Cost
import GeneralDeltaIP.PruneBranches.Results

/-! # Strict triangular descent while retaining a prescribed minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

theorem Thin.minor (h : Thin U V) : HasMinor U V := by
  obtain ⟨S,_,small⟩ := h 0
  exact (Minor.refl.has.project S).trans small

theorem Pivot.descend [Fintype E] [Fintype M] [Fintype I] [Fintype J]
    {X : Space I} {Y : Space J}
    (hl : Lifts A (Binary.rowSpace A)) (h : Pivot A W D x t) (flex : Flexible A x W S)
    (dis : Disjoint W S) (minor : HasMinor (project (center (Binary.rowSpace A) W) S) V)
    (first : Thin V X) (second : Thin X Y) :
    ∃ R : Set E, HasMinor (project (Binary.rowSpace A) R) Y ∧
      tau (project (Binary.rowSpace A) R) < maxLength A := by
  obtain ⟨T,sub,⟨y,hy,same⟩,next⟩ := thinInside _ _ _ _ minor first (cocycle A t)
  obtain ⟨v,hv,off⟩ := h.flex flex hy same sub
  exact hv.forget hl (dis.mono_right sub) off next second

theorem stepDown : StepDown := by
  intro E M I J _ _ _ _ U V X Y large one two
  obtain ⟨W,S,T,ws,wt,minor,first,last,ind⟩ := branches U V large
  by_cases reg : Regular (project U W)
  · exact ⟨W,minor.trans (one.minor.trans two.minor),Or.inl reg⟩
  obtain ⟨r,A,hl,best⟩ := exists_optimal U
  obtain ⟨D,x,t,pivot⟩ := findPivot U A hl W reg
  obtain ⟨basis,rfl⟩ := hl
  have proof : Lifts A (Binary.rowSpace A) := ⟨basis,rfl⟩
  rcases choose_flexible x ind with left|right
  · obtain ⟨R,held,bound⟩ := pivot.descend proof left ws first one two
    exact ⟨R,held,Or.inr (by omega)⟩
  obtain ⟨R,held,bound⟩ := pivot.descend proof right wt last one two
  exact ⟨R,held,Or.inr (by omega)⟩

theorem retention : Retention := retention_of_step stepDown

end GroupOptimization.GeneralDeltaIP.Prune
