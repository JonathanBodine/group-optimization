module

public import GroupOptimization.FirstAppendices.Necessary

/-!
# A submodular integer separator

Proposition E.1 uses an incidence penalty for each missing singleton.
The alternative separator used in the classification proof charges once
per selected monomial with missing singletons.
-/

@[expose] public section

namespace GroupOptimization.Monomial

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Proposition E.1. Variables whose singleton monomials are selected in A. -/
def support (A : Finset (Finset V)) : Finset V := univ.filter fun i ↦ {i} ∈ A

/-- Proposition E.1. Selected monomials of degree at least two. -/
def large (A : Finset (Finset V)) : Finset (Finset V) := A.filter fun S ↦ 2 ≤ S.card

/-- Proposition E.1. Selected higher monomials with all their singletons present. -/
def valid (A : Finset (Finset V)) : Finset (Finset V) :=
  (large A).filter fun S ↦ S ⊆ support A

/-- Proposition E.1. The absence indicator z∅ is zero if the empty monomial is omitted. -/
def miss (E A : Finset (Finset V)) : ℕ := if ∅ ∈ E ∧ ∅ ∉ A then 1 else 0

/-- Proposition E.1. An alternative integer separator for the same strict sublevel set.
Each selected higher monomial contributes −2 when supported and 10 otherwise. -/
def penalty (E : Finset (Finset V)) (r : ℕ) (A : Finset (Finset V)) : ℤ :=
  if r ≤ 1 then (miss E A : ℤ) - 1 else
    -(if r = 2 then 10 else 9) + 5 * (support A).card +
      10 * (large A).card - 12 * (valid A).card + 12 * miss E A

@[simp] theorem mem_support {A : Finset (Finset V)} {i : V} :
    i ∈ support A ↔ {i} ∈ A := by simp [support]

private theorem support_modular (A B : Finset (Finset V)) :
    (support (A ∪ B)).card + (support (A ∩ B)).card =
      (support A).card + (support B).card := by
  rw [show support (A ∪ B) = support A ∪ support B by ext; simp,
    show support (A ∩ B) = support A ∩ support B by ext; simp]
  exact card_union_add_card_inter _ _

omit [Fintype V] in
private theorem large_modular (A B : Finset (Finset V)) :
    (large (A ∪ B)).card + (large (A ∩ B)).card = (large A).card + (large B).card := by
  rw [show large (A ∪ B) = large A ∪ large B by ext; simp [large]; tauto,
    show large (A ∩ B) = large A ∩ large B by ext; simp [large]; tauto]
  exact card_union_add_card_inter _ _

omit [Fintype V] in
private theorem miss_modular (E A B : Finset (Finset V)) :
    miss E (A ∪ B) + miss E (A ∩ B) = miss E A + miss E B := by
  by_cases ha : ∅ ∈ A <;> by_cases hb : ∅ ∈ B <;> simp [miss,ha,hb]

private theorem valid_supermodular (A B : Finset (Finset V)) :
    (valid A).card + (valid B).card ≤ (valid (A ∪ B)).card + (valid (A ∩ B)).card := by
  have mono {A B : Finset (Finset V)} (h : A ⊆ B) : valid A ⊆ valid B := by
    simp only [Finset.subset_iff,valid,large,mem_filter,mem_support]
    rintro S ⟨⟨ha,hc⟩,hs⟩
    exact ⟨⟨h ha,hc⟩,fun i hi ↦ h (hs hi)⟩
  rw [← card_union_add_card_inter]
  refine Nat.add_le_add (card_le_card (union_subset (mono subset_union_left)
    (mono subset_union_right))) (card_le_card ?_)
  simp only [Finset.subset_iff,valid,large,mem_filter,mem_support,mem_inter]
  rintro S ⟨⟨⟨ha,hc⟩,hs⟩,⟨⟨hb,_⟩,ht⟩⟩
  exact ⟨⟨⟨ha,hb⟩,hc⟩,fun i hi ↦ ⟨hs hi,ht hi⟩⟩

theorem penalty_submodular (E : Finset (Finset V)) (r : ℕ) (A B : Finset (Finset V)) :
    penalty E r (A ∩ B) + penalty E r (A ∪ B) ≤ penalty E r A + penalty E r B := by
  have hm := miss_modular E A B
  have hs := support_modular A B
  have hl := large_modular A B
  have hv := valid_supermodular A B
  unfold penalty
  split <;> omega

end GroupOptimization.Monomial
