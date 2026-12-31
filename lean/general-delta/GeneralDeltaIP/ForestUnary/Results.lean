import GeneralDeltaChallenges.ForestMatch
import GeneralDeltaIP.ForestVote.Results

/-! # Voting on the part of a rooted path beyond its last terminal -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open scoped Classical

private theorem anchor_term {V : Type} {T : Tree V} {H : Finset V} {S : Set V}
    (anchor : T.anchors H S) (a : V → ℚ) (x : ℚ) :
    term a S x ∈ correction T H a := by
  rcases anchor with rfl | ⟨t,ht,rfl⟩
  · have zero : term a ∅ x = 0 := by ext; simp [term,mark]
    rw [zero]
    exact Submodule.zero_mem _
  have eq : term a (T.P t) x = x • term a (T.P t) 1 := by
    funext i
    simp only [term,Pi.smul_apply,smul_eq_mul,mul_one]
    ring
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,ht,rfl⟩)

theorem alignOne : AlignOne := by
  intro V T H A f R u b regions signs manyR hb blocks
  obtain ⟨S,anchor,sub,contains,closed,constant⟩ := regions.rooted u
  have clear : Disjoint (T.P u \ S) (disagree A b R) := by
    apply Set.disjoint_left.mpr
    rintro i ⟨hi,out⟩ hit
    rcases blocks with empty | ⟨⟨t,ht,termT,deep⟩,_⟩
    · exact Set.notMem_empty i (empty ▸ (show i ∈ T.P u ∩ disagree A b R from ⟨hi,hit⟩))
    have below := T.chain hi ht.1 (deep i ⟨hi,hit⟩)
    have inS := contains t termT ht.1
    rcases anchor with rfl|⟨v,_,rfl⟩
    · exact Set.notMem_empty t inS
    exact out (T.nested inS below)
  obtain ⟨x,hx,agrees⟩ := (voteWorks A f signs).2 b R (T.P u \ S)
    hb manyR constant clear (Or.inr closed)
  refine ⟨x,hx,?_⟩
  intro i hi
  have eq : term (chooseRow A f) (T.P u) x - term (A i) (T.P u) (b i) =
      term (chooseRow A f) S x - term (A i) S (b i) := by
    funext t
    by_cases h : t ∈ S
    · simp [term,mark,h,sub h]
    by_cases ht : t ∈ T.P u
    · simp [term,mark,h,ht,agrees i hi t ⟨ht,h⟩]
    simp [term,mark,h,ht]
  rw [eq]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (anchor_term anchor _ _))
    (Submodule.mem_sup_right (anchor_term anchor _ _))

theorem align_of (opp : AlignOpposite) : Align := by
  intro V T H A f R u v b₁ b₂ regions signs manyR h₁ h₂ clean
  by_cases h : opposite R b₁ b₂
  · exact opp T H A f R u v b₁ b₂ regions signs h h₁ clean
  rw [cleanColumn,ite_eq_right h] at clean
  obtain ⟨x,hx,left⟩ := alignOne T H A f R u b₁ regions signs manyR h₁ clean.1
  obtain ⟨y,hy,right⟩ := alignOne T H A f R v b₂ regions signs manyR h₂ clean.2
  refine ⟨x,y,hx,hy,?_⟩
  intro i hi
  rw [column,column,add_sub_add_comm]
  exact Submodule.add_mem _ (left i hi) (right i hi)

end GroupOptimization.GeneralDeltaIP.ForestLift
