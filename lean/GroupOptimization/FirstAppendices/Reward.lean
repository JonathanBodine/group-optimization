module

public import GroupOptimization.FirstAppendices.Design
public import GroupOptimization.FirstAppendices.Enumeration

/-!
# A sharp obstruction at depth five

Paper I, Proposition A.1. All data are explicit integers. Every
list of calls giving correct ordinary answers misses the unique
constrained optimum.
-/

@[expose] public section

namespace GroupOptimization.Witt

open Finset GroupSFM

/-- Propositions A.1 and A.2. Each block has weight 17, independent of its size. -/
def weight (_ : Index) : ℕ := 17

/-- Proposition A.1. Block B contributes 17 exactly when X contains its complement. -/
def bonus (X : Finset Point) (i : Index) : ℤ :=
  if forced i ⊆ X then weight i else 0

/-- Proposition A.1. F(X) is the sum of the block bonuses minus the size of X. -/
def reward (X : Finset Point) : ℤ := -(X.card : ℤ) + ∑ i, bonus X i

theorem bonus_nn (X : Finset Point) (i : Index) : 0 ≤ bonus X i := by
  unfold bonus
  split <;> omega

theorem supermodular (X Y : Finset Point) :
    reward X + reward Y ≤ reward (X ∩ Y) + reward (X ∪ Y) := by
  have h (i) : bonus X i + bonus Y i ≤ bonus (X ∩ Y) i + bonus (X ∪ Y) i := by
    by_cases hx : forced i ⊆ X
    · have hu := hx.trans (subset_union_left (s₂ := Y))
      by_cases hy : forced i ⊆ Y
      · simp [bonus,hx,hy,hu,subset_inter hx hy]
      simpa only [bonus,ite_eq_left hx,ite_eq_right hy,ite_eq_left hu,add_zero]
        using le_add_of_nonneg_left (a := (weight i : ℤ)) (bonus_nn (X ∩ Y) i)
    by_cases hy : forced i ⊆ Y
    · have hu := hy.trans (subset_union_right (s₁ := X))
      simpa only [bonus,ite_eq_right hx,ite_eq_left hy,ite_eq_left hu,zero_add]
        using le_add_of_nonneg_left (a := (weight i : ℤ)) (bonus_nn (X ∩ Y) i)
    simpa only [bonus,ite_eq_right hx,ite_eq_right hy,zero_add]
      using add_nonneg (bonus_nn (X ∩ Y) i) (bonus_nn (X ∪ Y) i)
  have ht := sum_le_sum (s := univ) (fun i _ ↦ h i)
  rw [sum_add_distrib,sum_add_distrib] at ht
  unfold reward
  have := card_union_add_card_inter X Y
  omega

private theorem vanishes {X : Finset Point} (h : X.card < 15) :
    reward X = -(X.card : ℤ) := by
  have hz (i) : ¬ forced i ⊆ X := fun hs ↦
    h.not_ge ((forced_card i).1.trans (card_le_card hs))
  simp [reward,bonus,hz]

theorem empty : reward ∅ = 0 := by rw [vanishes (by simp)]; simp

theorem negative {X : Finset Point} (h : X ≠ ∅) (h6 : X.card % 6 = 0) :
    reward X < 0 := by
  have ht : X.card ≤ 23 := (card_le_univ _).trans_eq point_count
  have hp : 0 < X.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  by_cases hl : X.card < 15
  · rw [vanishes hl]
    omega
  have hc : X.card = 18 := by omega
  have hx : Xᶜ.card = 5 := by rw [card_compl,point_count,hc]
  obtain ⟨i,hi,hu⟩ := unique_block hx
  have hs : forced i ⊆ X := by simpa [forced] using compl_le_compl hi
  have he : (∑ j, bonus X j) = bonus X i := by
    apply sum_eq_single_of_mem i (mem_univ _)
    intro j _ hn
    have h : ¬ forced j ⊆ X := fun hs ↦ hn (hu _ (by simpa [forced] using compl_le_compl hs))
    simp [bonus,h]
  rw [reward,he,bonus,ite_eq_left hs,weight]
  omega

theorem forced_positive (i : Index) : 0 < reward (forced i) := by
  have h := single_le_sum (s := univ) (f := bonus (forced i))
    (fun j _ ↦ bonus_nn _ j) (mem_univ i)
  rw [bonus,ite_eq_left (Subset.refl _),weight] at h
  have := (forced_card i).2
  unfold reward
  omega

theorem contains_forced {X : Finset Point} (h : 0 < reward X) :
    ∃ i, forced i ⊆ X := by
  by_contra! hn
  simp [reward,bonus,hn] at h
  omega

def Meets (P : Finset Point) : Prop :=
  ∀ X, 0 < reward X → (X ∩ P).Nonempty

theorem transversal :
    (∃ P : Finset Point, P.card = 6 ∧ Meets P) ∧
    ∀ P : Finset Point, Meets P → 6 ≤ P.card := by
  obtain ⟨P,hp,hm⟩ := hit
  refine ⟨⟨P,hp,fun X hx ↦ ?_⟩,fun Q hq ↦ ?_⟩
  · obtain ⟨i,hi⟩ := contains_forced hx
    exact (hm i).mono (inter_subset_inter hi (Subset.refl _))
  · by_contra! hn
    obtain ⟨i,hi⟩ := avoid (show Q.card ≤ 5 by omega)
    exact (hq _ (forced_positive i)).ne_empty (disjoint_iff_inter_eq_empty.mp hi)

/-- Paper I, Proposition A.1, including the obstruction to the
actual candidate list on the full Boolean lattice. -/
theorem six :
    Fintype.card Point = 23 ∧
    (∀ X Y, reward X + reward Y ≤ reward (X ∩ Y) + reward (X ∪ Y)) ∧
    reward ∅ = 0 ∧ (∀ X : Finset Point, X ≠ ∅ → 6 ∣ X.card → reward X < 0) ∧
    (∃ P : Finset Point, P.card = 6 ∧ Meets P) ∧
    (∀ P : Finset Point, Meets P → 6 ≤ P.card) ∧
    UniqueCongruent univ (-reward) ∅ 0 6 ∧ Misses univ (-reward) ∅ 5 := by
  refine ⟨point_count,supermodular,empty,fun _ hx hd ↦ negative hx (Nat.mod_eq_zero_of_dvd hd),
    transversal.1,transversal.2,⟨mem_univ _,by simp,fun X _ h6 hx ↦ ?_⟩,?_⟩
  · simpa [empty] using neg_lt_neg (negative hx h6)
  have hL : GroupOptimization.Positive.UnionInterClosed (univ : Finset (Finset Point)) :=
    ⟨fun _ _ _ _ ↦ mem_univ _,fun _ _ _ _ ↦ mem_univ _⟩
  have hf : SubmodularOn univ (-reward) := by
    intro X Y _ _
    simp only [Pi.neg_apply]
    have := supermodular X Y
    omega
  refine misses_of_better hL hf fun Q hq _ ↦ ?_
  obtain ⟨i,hi⟩ := avoid hq
  exact ⟨_,mem_univ _,empty_subset _,hi,by simpa [empty] using neg_lt_neg (forced_positive i)⟩

end GroupOptimization.Witt
