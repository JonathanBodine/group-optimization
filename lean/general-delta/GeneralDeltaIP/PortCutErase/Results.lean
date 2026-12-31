import GeneralDeltaChallenges.PortCutErase
import GeneralDeltaIP.PortCutCross.Results

/-! # Cost and support of erasing the two cross rectangles -/

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Module Relations TableEdit
open scoped Classical

variable {E I : Type} {p : I → E} {f : Chart I E}

theorem eraseCost : EraseCost := by
  intro E I _ _ p f L R m id cover budget
  have pivot : (p ⁻¹' L) ∪ (p ⁻¹' R) = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ cover (Set.mem_range_self i)
  have size := Set.ncard_union_le (p ⁻¹' L) (p ⁻¹' R)
  rw [pivot,Set.ncard_univ,Nat.card_eq_fintype_card] at size
  have dim := LinearMap.finrank_range_le f
  rw [finrank_pi] at dim
  have left := crossRank p f L id
  have right := crossRank p f R id
  rw [loss,rectified,sub_sub_cancel]
  have sub : LinearMap.range (cross p f L + cross p f R) ≤
      LinearMap.range (cross p f L) ⊔ LinearMap.range (cross p f R) := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
  apply (Submodule.finrank_mono sub).trans
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (cross p f L))
    (LinearMap.range (cross p f R))
  omega

private theorem pivot_zero (id : Identity p f) (L : Set E) (x : Bits I) (i : I) :
    cross p f L x (p i) = 0 := by
  change L.indicator (f ((p ⁻¹' L)ᶜ.indicator x)) (p i) = 0
  by_cases h : p i ∈ L
  · rw [Set.indicator_of_mem h,id,Set.indicator_of_notMem (by simpa using h)]
  exact Set.indicator_of_notMem h _

private theorem cross_apply (p : I → E) (f : Chart I E) (L : Set E) (i : I) (e : E) :
    entry (cross p f L) i e = if e ∈ L ∧ p i ∉ L then entry f i e else 0 := by
  have single : (mask (p ⁻¹' L)ᶜ) (Pi.single i 1) =
      if p i ∈ L then 0 else Pi.single i 1 := by
    funext j
    by_cases eq : j = i
    · subst j
      by_cases h : p i ∈ L <;> simp [mask,h]
    by_cases h : p i ∈ L <;> by_cases h' : p j ∈ L <;>
      simp [mask,h,h',Pi.single_eq_of_ne eq]
  simp only [entry,cross,LinearMap.comp_apply,single]
  by_cases a : e ∈ L <;> by_cases b : p i ∈ L <;> simp [mask,a,b]

theorem eraseEntries : EraseEntries := by
  intro E I p f L R id dis
  constructor
  · intro x i
    simp only [rectified,LinearMap.sub_apply,LinearMap.add_apply,Pi.sub_apply,Pi.add_apply,
      pivot_zero id,id x i,add_zero,sub_zero]
  intro i e hit
  change entry f i e - (entry (cross p f L) i e + entry (cross p f R) i e) ≠ 0 at hit
  rw [cross_apply,cross_apply] at hit
  by_cases l : e ∈ L
  · have r := Set.disjoint_left.mp dis l
    by_cases a : p i ∈ L <;> simp [l,r,a] at hit ⊢
    exact hit
  by_cases r : e ∈ R
  · by_cases a : p i ∈ R <;> simp [l,r,a] at hit ⊢
    exact hit
  simpa [l,r] using hit

end GroupOptimization.GeneralDeltaIP.PortCut
