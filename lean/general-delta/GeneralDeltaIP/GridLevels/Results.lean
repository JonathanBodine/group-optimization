import GeneralDeltaIP.GridLevels.Basic
import GeneralDeltaIP.GridResponse.Results

/-! # The prefix table after retaining one row of each active type per gap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y : Set E} {P Q : Set (Set E)} {t l : ℕ}
    {f : E → ℕ} {w : E → Bits E} {z : E → RowType t} {H : E → Set (RowType t)}
    {W : Set E} {Z : Set (RowType t)} {σ : Set E → ℕ} {F : Set (Set (RowType t))}

theorem Repeated.chosen (h : Repeated U X Y P Q t f w z H W Z σ F)
    {q : Fin l → Set E} (s : Schedule Q σ q) (hl : 1 ≤ l) :
    ∃ c : Set (RowType t) → Fin l → E, ∀ D ∈ F, ∀ i,
      c D i ∈ q i ∧ H (c D i) ∩ Z = D := by
  obtain ⟨e,_⟩ := h.table.bundle.nonempty _ (h.win.sub (s.1 ⟨0,hl⟩))
  let _ : Nonempty E := ⟨e⟩
  have get (D : Set (RowType t)) (hd : D ∈ F) (i : Fin l) :
      ∃ e ∈ q i, H e ∩ Z = D := (h.same _ (s.1 i)).symm.subset hd
  choose! c mem val using get
  exact ⟨c,fun D hd i ↦ ⟨mem D hd i,val D hd i⟩⟩

theorem makeLevels : MakeLevels := by
  intro E _ U X Y P Q t f w z H W Z σ F l h size hl
  obtain ⟨q,s⟩ := h.win.schedule size
  obtain ⟨r,gap⟩ := h.gap_rows s hl
  obtain ⟨c,get⟩ := h.chosen s hl
  let R := ordinary X Y P
  let B := X ∪ R
  let K := r '' levelSet F l
  have row : K ⊆ R := by
    rintro _ ⟨⟨a,i⟩,ai,rfl⟩
    exact h.win.rows (gap.2 _ ai.1 i).1
  have sub : K ⊆ B := row.trans Set.subset_union_right
  obtain ⟨base,axes⟩ := h.table.axes.retained h.table.first
    (show B \ K ⊆ B from Set.sdiff_subset)
  have eq : B \ (B \ K) = K := by
    ext e
    have hsub : e ∈ K → e ∈ B := fun he ↦ sub he
    simp only [Set.mem_sdiff]
    tauto
  rw [eq] at base axes
  have inside (D) (hd : D ∈ F) (j) : c D j ∈ ⋃₀ P :=
    ⟨q j,h.win.sub (s.1 j),(get D hd j).1⟩
  refine ⟨B \ K,r,c,gap.injective (h.table.bundle.toPieces.subset h.win.sub),base,
    axes,Set.disjoint_left.mpr fun _ hk hy ↦ row hk (.inl (.inr hy)),?_,?_,?_⟩
  · intro a ha b hb i j same
    have left := gap.2 a ha i
    have right := gap.2 b hb j
    exact left.2.1.symm.trans (((h.table.tag _ (h.win.rows left.1) _
      (h.win.rows right.1)).mpr same).trans right.2.1)
  · exact fun D hd j mem ↦ row mem (.inr (inside D hd j))
  · intro a ha i D hd j
    obtain ⟨mem,code,cmp⟩ := gap.2 a ha i
    have az := h.support ⟨_,s.1 i⟩ ha
    have hit : a ∈ H (c D j) ↔ a ∈ D := by
      have := (get D hd j).2
      exact (and_iff_left az).symm.trans (Set.ext_iff.mp this a)
    simp only [h.table.bit _ (h.win.rows mem) _ (inside D hd j),code,
      cmp j _ (get D hd j).1,hit]

end GroupOptimization.GeneralDeltaIP.Grid
