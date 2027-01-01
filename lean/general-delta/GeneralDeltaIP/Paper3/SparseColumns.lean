import GeneralDeltaIP.Paper3.SparseCross
import GeneralDeltaIP.Paper3.SparsePredict

/-!
# Independent column sets and restriction to a square
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Module Submodule

def Independent (A : I → Word K V) (x : J → V) :=
  LinearIndependent K (fun j i ↦ A i (x j))

private theorem columns_of_rows {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J K) (ind : LinearIndependent K M.row)
    (eq : Fintype.card I = Fintype.card J) : LinearIndependent K M.col := by
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
    ← rank_eq_finrank_span_cols,rank_eq_finrank_span_row,finrank_span_eq_card ind,eq]

theorem basisColumns [Fintype V] [Fintype I] [Fintype J] (A : I → Word K V)
    (Y : Set V) (x : J → V) (ind : LinearIndependent K (restrictions A Y))
    (size : Fintype.card I = Y.ncard) (inj : Injective x) (sub : Set.range x ⊆ Y) :
    ∃ f : J → I, Injective f ∧ Independent (A ∘ f) x := by
  let g : J → Y := fun j ↦ ⟨x j,sub (Set.mem_range_self _)⟩
  have ig : Injective g := fun _ _ eq ↦ inj (congrArg Subtype.val eq)
  let M : Matrix I Y K := Matrix.of (restrictions A Y)
  have full := columns_of_rows M ind (by
    rw [← Nat.card_eq_fintype_card (α := ↥Y),Nat.card_coe_set_eq,size])
  let N := M.submatrix id g
  have cols : LinearIndependent K N.col := full.comp g ig
  obtain ⟨B,_,_,spans,rows⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K N.row) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at spans
  have same : span K (Set.range (N.row ∘ (Subtype.val : B → I))) =
      span K (Set.range N.row) := by
    rw [Set.range_comp,Subtype.range_coe]
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr spans)
  have hr : LinearIndependent K (N.row ∘ (Subtype.val : B → I)) := rows
  have eq : Fintype.card J = Fintype.card B := by
    rw [← finrank_span_eq_card cols,← finrank_span_eq_card hr,same,
      ← N.rank_eq_finrank_span_cols,N.rank_eq_finrank_span_row]
  let e := Fintype.equivOfCardEq eq
  let f := (Subtype.val : B → I) ∘ e
  exact ⟨f,Subtype.val_injective.comp e.injective,
    columns_of_rows (N.submatrix f id) (hr.comp e e.injective) rfl⟩


variable [Fintype I] [Fintype V] {S : Set V}

/-- Pick a square of columns inside the specified set. -/
theorem basis (ind : LinearIndependent K (restrictions A S)) :
    ∃ T ⊆ S, T.ncard = Fintype.card I ∧ LinearIndependent K (restrictions A T) := by
  let f : V → Word K I := fun v i ↦ A i v
  have dim (Y : Set V) :
      finrank K (span K (f '' Y)) = (Matrix.of (restrictions A Y)).rank := by
    rw [rank_eq_finrank_span_cols]
    have eq : (f '' Y) = Set.range (Matrix.of (restrictions A Y)).col := by
      ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨⟨v,hv⟩,rfl⟩
      · rintro ⟨v,rfl⟩
        exact ⟨v.val,v.property,rfl⟩
    rw [eq]
  obtain ⟨T,sub,_,spans,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K f) (Set.empty_subset S)
  have same : span K (f '' T) = span K (f '' S) :=
    le_antisymm (span_mono (Set.image_mono sub)) (span_le.mpr spans)
  have rank : finrank K (span K (f '' T)) = Fintype.card I := by
    rw [same,dim]
    exact (row_rank _).mpr ind
  refine ⟨T,sub,?_,(row_rank (Matrix.of (restrictions A T))).mp ?_⟩
  · rw [←rank,← Set.fintypeCard_eq_ncard,← finrank_span_eq_card
      (show LinearIndependent K (f ∘ (Subtype.val : T → V)) from hi),Set.range_comp,Subtype.range_coe]
  rwa [←dim]

theorem insideBound {X Y Z : Set V} (limit : Limit m c h n) (even : Even A)
    (safe : Safe (system a z A) C m) (size : C.card ≤ c)
    (left : LinearIndependent K (restrictions A X))
    (right : LinearIndependent K (restrictions A Y)) (card : Fintype.card I = Y.ncard)
    (dis : Disjoint X Y) (sub : Z ⊆ Y) (mobile : Switch.Mobile a z (X ∪ Z) h) :
    Z.ncard ≤ n := by
  obtain ⟨f,inj,ind⟩ := basisColumns A Y (Subtype.val : Z → V) right card
    Subtype.val_injective (by rwa [Subtype.range_coe])
  let M : Matrix Z Z K := Matrix.of (restrictions (A ∘ f) Z)
  have cols : LinearIndependent K M.col := ind
  have rows : LinearIndependent K M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
      ← rank_eq_finrank_span_row,rank_eq_finrank_span_cols,finrank_span_eq_card cols]
  have rich : Rich (A ∘ f) (X ∪ Z) :=
    ⟨X,Z,Set.subset_union_left,Set.subset_union_right,dis.mono_right sub,
      left.injective.comp inj,rows.injective⟩
  rw [← Set.fintypeCard_eq_ncard]
  exact limit (A := A ∘ f) (fun j ↦ even (f j))
    (safe.below (unsigned (rowMinor a z A f inj))) size mobile rich

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
