import TrimodularIP.Obstruction.Crossed
import TrimodularIP.Obstruction.Marked
import TrimodularIP.Obstruction.Ramsey
import TrimodularIP.Linkage.Listing

/-! # Ramsey reduction of Lemma 6.11 to Lemma 6.9(i) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

omit [Fintype ι] in
theorem three_members (hc : 3 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ l ∈ S, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
  obtain ⟨T,ht,hT⟩ := exists_subset_card_eq hc
  obtain ⟨i,j,l,hij,hil,hjl,rfl⟩ := card_eq_three.mp hT
  exact ⟨i,ht (by simp),j,ht (by simp),l,ht (by simp),hij,hil,hjl⟩

namespace Isolated
variable (H : Isolated h S)
include H

theorem cover_small (ht : T ⊆ S) (hc : Covered h T) : T.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨i,hi,j,hj,l,hl,hij,hil,hjl⟩ := three_members hgt
  exact H.missing i (ht hi) j (ht hj) l (ht hl) hij hil hjl
    (hc.mono (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hl))))

theorem no_two_covers (hc : 5 ≤ S.card) : ¬ TwoCovers h S := by
  rintro ⟨T,U,ht,hu,ct,cu,_,_,hs⟩
  have := (card_le_card hs).trans (card_union_le T U)
  have := H.cover_small ht ct
  have := H.cover_small hu cu
  omega

theorem force_crossing (hex : Excludes D F γ) (hc : ramseyBound 5 < S.card) :
    ∃ T ⊆ S, T.card = 5 ∧ Isolated h T ∧ NoMulti D I T ∧ Crossed D F I T := by
  obtain ⟨T,ht,hT,hm⟩ := homogeneous (Marked D I) hc
  have HH := H.restrict ht
  rcases hm with ha|ha
  · exact (HH.marked hex hT ha).elim
  have hcl : Clear D I T := fun U hU hu ↦ ha U hU hu.1 hu
  obtain ⟨i,hi,j,hj,l,hl,hij,hil,hjl⟩ := three_members (show 3 ≤ T.card by omega)
  exact ⟨T,ht,hT,HH,hcl.noMulti h hex,HH.crossed hex hcl hi hj hl hij hil hjl⟩

end Isolated
end GroupOptimization.TrimodularIP.Obstruction
