import GeneralDeltaChallenges.GridPattern
import GeneralDeltaIP.GridResponse.Results

/-! # The rank contribution of repeated rows -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Few

open Binary Relations Mark Block Module
open scoped Classical

variable {E : Type} [Fintype E] {V U : Space E} {K X Y D : Set E}
    {w : E → Bits E} {t : ℕ} {z : E → RowType t}

/-- Only one projected basis word is needed per row type. -/
theorem rank_types (basis : IsBasis V K) (axes : Axes V K w)
    (same : ∀ r ∈ K, ∀ s ∈ K, z r = z s → ∀ i ∈ Y, w r i = w s i) :
    rk V Y ≤ (z '' K).ncard := by
  let row (r : E) := restrictCoords (ZMod 2) Y (w r)
  have span : project V Y ≤ Submodule.span (ZMod 2) (row '' K) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    rw [basis.expand axes hx,map_sum]
    apply Submodule.sum_mem
    intro r hr
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r,Set.mem_toFinset.mp hr,rfl⟩)
  refine (Submodule.finrank_mono span).trans ((finrank_span_le_ncard _ (Set.toFinite _)).trans ?_)
  choose rep inside eq using fun a : ↥(z '' K) ↦
    (show ∃ i ∈ K, z i = a.val from a.property)
  have onto : row '' K ⊆ Set.range (fun a ↦ row (rep a)) := by
    rintro _ ⟨r,hr,rfl⟩
    let a : ↥(z '' K) := ⟨z r,⟨r,hr,rfl⟩⟩
    exact ⟨a,funext fun i ↦ same _ (inside a) r hr (eq a) i i.property⟩
  apply (Set.ncard_le_ncard onto).trans
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective

theorem retained_rank (ind : rk U (Y ∪ D) = (Y ∪ D).ncard) (off : Disjoint Y D) :
    rk (center U D) Y = Y.ncard := by
  have pin := Outside.pin_rank U D Y
  rw [ind,Set.ncard_union_eq off,Capacity.sub_ind ind Set.subset_union_right] at pin
  omega

theorem remaining (R : Set E) (sub : K ⊆ R) (off : Disjoint X R)
    (basis : IsBasis U (X ∪ R)) (axes : Axes U (X ∪ R) w) :
    IsBasis (center (center U (R \ K)) X) K ∧ Axes (center (center U (R \ K)) X) K w := by
  have inc : (R \ K) ∪ X ⊆ X ∪ R := Set.union_subset
    (Set.sdiff_subset.trans Set.subset_union_right) Set.subset_union_left
  have eq : (X ∪ R) \ ((R \ K) ∪ X) = K := by
    ext i
    have : i ∈ K → i ∈ R := fun hi ↦ sub hi
    have : i ∈ X → i ∉ R := fun hi ↦ Set.disjoint_left.mp off hi
    simp only [Set.mem_union,Set.mem_sdiff]
    tauto
  have result := axes.retained basis inc
  rwa [eq,center_union] at result

end GroupOptimization.GeneralDeltaIP.Grid.Few
