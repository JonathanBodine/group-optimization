import GeneralDeltaChallenges.SwitchColumns
import GeneralDeltaIP.SwitchDiagonal.Results

/-! # Extracting a square array and switching its columns independently -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Matrix Module Function Submodule
open scoped Classical

private theorem columns_of_rows {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J (ZMod 2)) (ind : LinearIndependent (ZMod 2) M.row)
    (eq : Fintype.card I = Fintype.card J) : LinearIndependent (ZMod 2) M.col := by
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
    ← rank_eq_finrank_span_cols,rank_eq_finrank_span_row,finrank_span_eq_card ind,eq]

theorem basisColumns : BasisColumns := by
  intro V I J _ _ _ A Y x ind size inj sub
  let g : J → Y := fun j ↦ ⟨x j,sub (Set.mem_range_self _)⟩
  have ig : Injective g := fun _ _ eq ↦ inj (congrArg Subtype.val eq)
  let M : Matrix I Y (ZMod 2) := Matrix.of (restrictions A Y)
  have full := columns_of_rows M ind (by
    rw [← Nat.card_eq_fintype_card (α := ↥Y),Nat.card_coe_set_eq,size])
  let N := M.submatrix id g
  have cols : LinearIndependent (ZMod 2) N.col := full.comp g ig
  obtain ⟨B,_,_,spans,rows⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) N.row) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at spans
  have same : span (ZMod 2) (Set.range (N.row ∘ (Subtype.val : B → I))) =
      span (ZMod 2) (Set.range N.row) := by
    rw [Set.range_comp,Subtype.range_coe]
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr spans)
  have hr : LinearIndependent (ZMod 2) (N.row ∘ (Subtype.val : B → I)) := rows
  have eq : Fintype.card J = Fintype.card B := by
    rw [← finrank_span_eq_card cols,← finrank_span_eq_card hr,same,
      ← N.rank_eq_finrank_span_cols,N.rank_eq_finrank_span_row]
  let e := Fintype.equivOfCardEq eq
  let f := (Subtype.val : B → I) ∘ e
  exact ⟨f,Subtype.val_injective.comp e.injective,
    columns_of_rows (N.submatrix f id) (hr.comp e e.injective) rfl⟩

theorem pickSquare : PickSquare := by
  intro I V _ A x f ind toggle
  let c (b : Bits I) (j : I) := f b (Pi.single j 1)
  have diff : (fun j ↦ c 1 j - c 0 j) = (fun j i ↦ A i (x j)) := by
    funext j i
    simp only [c,Pi.sub_apply,toggle 1,Pi.one_apply,one_mul,add_sub_cancel_left]
  obtain ⟨b,chosen⟩ := alternatives (c 1) (c 0) (by rw [diff]; exact ind)
  let s : Bits I := fun i ↦ if b i then 1 else 0
  have eq : c s = (fun j ↦ if b j then c 1 j else c 0 j) := by
    funext j i
    cases h : b j <;> simp [c,toggle s,toggle 1,s,h]
  rw [← eq] at chosen
  have inj : Injective (f s) := by
    intro u v same
    have van : ∑ i, (u-v) i • c s i = 0 := by
      have units : ∑ i, (u-v) i • (Pi.single i 1 : Bits I) = u-v := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply]
      simpa only [map_sum,map_smul,c,map_sub,same,sub_self] using congrArg (f s) units
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp chosen (u-v) van))
  exact ⟨s,inj,Finite.injective_iff_surjective.mp inj⟩

end GroupOptimization.GeneralDeltaIP.Switch
