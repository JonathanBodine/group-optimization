import GeneralDeltaIP.Separation.Select
import GeneralDeltaIP.Separation.Realize

/-! # Simultaneous rational and binary panels for an exact cut -/

namespace GroupOptimization.GeneralDeltaIP.Separation

open Binary Replication Saturation

private theorem clear_left {X Y K : Type} [Field K] {p q : ℕ}
    (L : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y) :
    ∀ z ∈ cleared L I J, read K I (read K Sum.inl z) = 0 :=
  fun _ hz ↦ funext fun i ↦ congrFun (LinearMap.mem_ker.mp hz.2) (.inl i)

private theorem clear_right {X Y K : Type} [Field K] {p q : ℕ}
    (L : Submodule K (X ⊕ Y → K)) (I : Fin p → X) (J : Fin q → Y) :
    ∀ z ∈ cleared L I J, read K J (read K Sum.inr z) = 0 :=
  fun _ hz ↦ funext fun i ↦ congrFun (LinearMap.mem_ker.mp hz.2) (.inr i)

theorem coordinates : Coordinates := by
  intro X Y _ _ L t h ht
  obtain ⟨I,hI⟩ := OddChart.choose (left L) rfl
  obtain ⟨J,hJ⟩ := OddChart.choose (right L) rfl
  obtain ⟨_,he,H,D,hD,hd,hx,_,hh⟩ := select L I J h rfl rfl ht hI hJ
  obtain ⟨P,hP,hB⟩ := realize _ _ I Sum.inl _ D hI
    (by rw [he]; exact injOn_inl L I J h hJ) (clear_left L I J)
    (by rw [he]; exact clear_left _ _ _) hd hx hh
  obtain ⟨Q,hQ,hF⟩ := realize _ _ J Sum.inr _ D hJ
    (by rw [he]; exact injOn_inr L I J h hI) (clear_right L I J)
    (by rw [he]; exact clear_right _ _ _) hd hx hh
  have hrow (i : Fin t) : Sum.elim (P.B.row i) (Q.B.row i) ∈ L := by
    have hl : D.row i ∈ cleared L I J := hd ▸ Submodule.subset_span ⟨i,rfl⟩
    rw [hB,hF]
    convert (show D.row i ∈ L from hl.1) using 1
    funext j
    cases j <;> rfl
  have hL := join_eq P Q L hP hQ hrow ht
  refine ⟨P,Q,⟨H,by rw [hF]; exact hD⟩,hL,hP,hQ,?_,?_⟩
  · rw [← hL,Panel.modTwo_join,Trace.copies_glue_inl]
  · rw [← hL,Panel.modTwo_join,Trace.copies_glue_inr]

end GroupOptimization.GeneralDeltaIP.Separation
