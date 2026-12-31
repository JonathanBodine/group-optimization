import GeneralDeltaChallenges.LaminarConverse
import GeneralDeltaIP.RepairTable.Results

/-! # The tables of a display as row restrictions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

open Interpolation

theorem onRows : OnRows := by
  intro I J _ _ f D k
  constructor
  · rintro ⟨g,lam,rk⟩
    let h := extend (Subtype.val : D → J) g 0
    have read (i : D) : h i.val = g i := Subtype.val_injective.extend_apply _ _ i
    refine ⟨h,?_,(Submodule.finrank_mono ?_).trans rk⟩
    · intro i hi j hj
      rw [read ⟨i,hi⟩,read ⟨j,hj⟩]
      exact lam _ (Set.mem_univ _) _ (Set.mem_univ _)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [Pi.sub_apply,read ⟨i,hi⟩]
    exact Submodule.subset_span ⟨⟨i,hi⟩,Set.mem_univ _,rfl⟩
  rintro ⟨g,lam,rk⟩
  refine ⟨fun i ↦ g i.val,fun i _ j _ ↦ lam _ i.property _ j.property,
    (Submodule.finrank_mono ?_).trans rk⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact Submodule.subset_span ⟨i.val,i.property,rfl⟩

theorem basisPins : BasisPins := by
  intro I J _ _ W H D v e base close R
  let A := (Subtype.val : D → J) '' R
  have sub : A ⊆ D := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have small := close (D \ A)
  rw [← (rowsSection W D v base A sub).1,map_rows] at small
  have eq : rows (fun i : D ↦ H (v i.val)) R = rows (H ∘ v) A := by
    unfold A
    rw [rows,rows,Set.image_image]
    rfl
  rw [eq]
  exact small

end GroupOptimization.GeneralDeltaIP.Laminar
