import GeneralDeltaIP.GridFewTypes.Rank
import GeneralDeltaIP.GridStraddle.Results

/-! # Whole strands bound the nullity of their union -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Few

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q : Set (Set E)}
    {X Y W A K : Set E} {t : ℕ} {f : E → ℕ} {w : E → Bits E}
    {z : E → RowType t} {H : E → Set (RowType t)} {Z : Set (RowType t)}
    {σ : Set E → ℕ} {F : Set (Set (RowType t))}

/-- Deleting one label per strand leaves an independent set. -/
theorem whole_bound (parts : Pieces Q)
    (whole : ∀ A ⊆ ⋃₀ Q, Dep U A → ∀ C ∈ Q, A ∩ C = ∅ ∨ C ⊆ A) :
    nullity U (⋃₀ Q) ≤ Q.ncard := by
  choose rep hit using fun C : Q ↦ parts.nonempty C.val C.property
  let L := Set.range rep
  have size : L.ncard ≤ Q.ncard := by
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization rep) Set.rangeFactorization_surjective
  have ind : (⋃₀ Q \ L).ncard ≤ rk U (⋃₀ Q \ L) := by
    by_contra! dep
    obtain ⟨B,sub,circ⟩ := find_circuit dep
    obtain ⟨i,hi⟩ := circ.nonempty
    obtain ⟨C,c,ic⟩ := (sub hi).1
    rcases whole B (sub.trans Set.sdiff_subset) circ.dependency C c with empty | full
    · exact empty.subset ⟨hi,ic⟩
    exact (sub (full (hit ⟨C,c⟩))).2 (Set.mem_range_self _)
  have le := ind.trans (Linking.mono U Set.sdiff_subset)
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (⋃₀ Q) L
  have bound := Set.ncard_le_ncard (show (⋃₀ Q) ∩ L ⊆ L from Set.inter_subset_right)
  unfold nullity
  omega

/-- A row whose type is absent from the pattern has no response anywhere
on the selected strands. -/
theorem silence (h : Repeated U X Y P Q t f w z H W Z σ F)
    (sub : A ⊆ ⋃₀ Q) (quiet : silent w (W ∩ z ⁻¹' (⋃₀ F)) A) :
    silent w W A := by
  intro r hr
  by_cases hit : z r ∈ ⋃₀ F
  · exact quiet r ⟨hr,hit⟩
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨C,c,ec⟩ := sub (Set.mem_toFinset.mp he)
  rw [h.table.bit r (h.win.rows hr) e ⟨C,h.win.sub c,ec⟩,ite_eq_right]
  intro pair
  have mem : H e ∩ Z ∈ F := by
    rw [← h.same C c]
    exact ⟨e,ec,rfl⟩
  exact hit ⟨_,mem,pair.2,h.win.types.subset ⟨r,hr,rfl⟩⟩

theorem nullity_bound (h : Repeated U X Y P Q t f w z H W Z σ F) (V : Space E)
    (axes : Axes V (W ∩ z ⁻¹' (⋃₀ F)) w) :
    nullity V (⋃₀ Q) ≤ Q.ncard := by
  apply whole_bound (h.table.bundle.toPieces.subset h.win.sub)
  intro A sub dep
  exact h.sums A sub (silence h sub fun r hr ↦
    (dep_iff_response _ _).mp dep _ (axes r hr).1)

end GroupOptimization.GeneralDeltaIP.Grid.Few
