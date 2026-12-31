import GeneralDeltaChallenges.GridThinning
import Mathlib.Combinatorics.Pigeonhole

/-! # Distinguishing masks and thinning a uniform family -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Function Finset
open scoped Classical

variable {E T : Type} {C : Set E} {M : T → Set E} {A B : Set T} {u : Bool}

theorem Uniform.mono (h : Uniform C M B u) (sub : A ⊆ B) : Uniform C M A u := by
  cases u <;> simp only [Uniform,Bool.false_eq_true,↓reduceIte] at h ⊢
  · obtain ⟨p,mem,inj,diff⟩ := h
    exact ⟨p,fun _ i ↦ mem (sub i),inj.mono sub,fun _ i _ j ↦ diff _ (sub i) _ (sub j)⟩
  obtain ⟨x,hx,y,hy,ne,diff⟩ := h
  exact ⟨x,hx,y,hy,ne,fun _ i ↦ diff _ (sub i)⟩

theorem twoMasks : TwoMasks := by
  intro E C S T s t
  obtain ⟨x,xs⟩ := s.2
  obtain ⟨y,yc,ys⟩ := Set.not_subset.mp s.1.2
  have xc := s.1.1 xs
  have opposite (a b : E) (ha : a ∈ S) (hb : b ∉ S) : a ≠ b ∧ (a ∈ S ↔ b ∉ S) :=
    ⟨fun eq ↦ hb (eq ▸ ha),iff_of_true ha hb⟩
  by_cases diff : x ∈ T ↔ y ∉ T
  · exact ⟨x,xc,y,yc,(opposite _ _ xs ys).1,(opposite _ _ xs ys).2,diff⟩
  have other : ∃ z ∈ C, x ∈ T ↔ z ∉ T := by
    by_cases xt : x ∈ T
    · obtain ⟨z,zc,zt⟩ := Set.not_subset.mp t.1.2
      exact ⟨z,zc,iff_of_true xt zt⟩
    obtain ⟨z,zt⟩ := t.2
    exact ⟨z,t.1.1 zt,by tauto⟩
  obtain ⟨z,zc,zt⟩ := other
  by_cases zs : z ∈ S
  · exact ⟨z,zc,y,yc,(opposite _ _ zs ys).1,(opposite _ _ zs ys).2,by tauto⟩
  exact ⟨x,xc,z,zc,(opposite _ _ xs zs).1,(opposite _ _ xs zs).2,zt⟩

namespace Thinning

theorem common [Fintype T] {K : Type} [Fintype K] [Nonempty K] (B : Set T)
    (color : T → K) (b : ℕ) (many : Fintype.card K * b ≤ B.ncard) :
    ∃ Q ⊆ B, Q.ncard = b ∧ ∃ k, ∀ i ∈ Q, color i = k := by
  have size : (univ : Finset K).card * b ≤ B.toFinset.card := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card_univ]
    exact many
  obtain ⟨k,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq large
  exact ⟨Q,fun _ hi ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hi)).1,
    (Set.ncard_coe_finset _).trans num,k,fun _ hi ↦ (mem_filter.mp (sub hi)).2⟩

def splits (S : Set E) (R : Set E) : Prop :=
  (∃ x ∈ S, x ∈ R) ∧ ∃ y ∈ S, y ∉ R

/-- If removing a position destroys variation, it has the unique value
different from every other position. -/
theorem essential {S R : Set E} {x : E} (both : splits S R)
    (lost : ¬ splits (S \ {x}) R) (y : E) (hy : y ∈ S) (ne : y ≠ x) :
    x ∈ R ↔ y ∉ R := by
  obtain ⟨⟨a,ha,yes⟩,b,hb,no⟩ := both
  constructor
  · intro xr yr
    have diff : b ≠ x := fun eq ↦ no (eq.symm ▸ xr)
    exact lost ⟨⟨y,⟨hy,ne⟩,yr⟩,b,⟨hb,diff⟩,no⟩
  intro yr
  by_contra xr
  have diff : a ≠ x := fun eq ↦ xr (eq ▸ yes)
  exact lost ⟨⟨a,⟨ha,diff⟩,yes⟩,y,⟨hy,ne⟩,yr⟩

end Thinning

end GroupOptimization.GeneralDeltaIP.Grid
