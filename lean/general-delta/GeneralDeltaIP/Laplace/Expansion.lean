import GeneralDeltaChallenges.Laplace
import Mathlib.Data.Finset.Powerset

/-! # Grouping the determinant by the rows used on the left

For a row set of the right cardinality we zero the left block outside
that set. Exactly the permutation terms assigned to the set remain.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Intersection.Laplace

open Matrix Finset Equiv

variable {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]

def leftRows (σ : Perm (A ⊕ B)) : Finset (A ⊕ B) :=
  univ.image (fun a : A => σ (.inl a))

theorem card_leftRows (σ : Perm (A ⊕ B)) :
    (leftRows σ).card = Fintype.card A := by
  rw [leftRows, card_image_of_injective, card_univ]
  exact σ.injective.comp Sum.inl_injective

theorem mem_leftRows (σ : Perm (A ⊕ B)) (a : A) : σ (.inl a) ∈ leftRows σ :=
  mem_image.mpr ⟨a, mem_univ _, rfl⟩

theorem notMem_leftRows (σ : Perm (A ⊕ B)) (b : B) : σ (.inr b) ∉ leftRows σ := by
  intro h
  obtain ⟨_, _, he⟩ := mem_image.mp h
  cases σ.injective he

variable (X : Matrix (A ⊕ B) A ℚ) (Y : Matrix (A ⊕ B) B ℚ)

def restrictLeft (s : Finset (A ⊕ B)) : Matrix (A ⊕ B) (A ⊕ B) ℚ :=
  fromCols (of fun i j => if i ∈ s then X i j else 0) Y

variable [Fintype B]

theorem det_restrictLeft (s : Finset (A ⊕ B)) (hs : s.card = Fintype.card A) :
    (restrictLeft X Y s).det =
      ∑ σ : Perm (A ⊕ B) with leftRows σ = s,
        Perm.sign σ • ∏ i, fromCols X Y (σ i) i := by
  rw [det_apply, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · subst s
    congr 1
    refine prod_congr rfl fun i _ => ?_
    cases i with
    | inl a => simp [restrictLeft, mem_leftRows]
    | inr b => rfl
  · have hex : ∃ a : A, σ (.inl a) ∉ s := by
      by_contra! hsub
      apply h
      refine eq_of_subset_of_card_le ?_ (by rw [hs, card_leftRows])
      intro i hi
      obtain ⟨a, _, rfl⟩ := mem_image.mp hi
      exact hsub a
    obtain ⟨a, ha⟩ := hex
    rw [prod_eq_zero (mem_univ (.inl a)) (by simp [restrictLeft, ha]), smul_zero]

theorem det_fromCols_eq_sum :
    (fromCols X Y).det =
      ∑ s ∈ powersetCard (Fintype.card A) (univ : Finset (A ⊕ B)),
        (restrictLeft X Y s).det := by
  let t := powersetCard (Fintype.card A) (univ : Finset (A ⊕ B))
  have hm : ∀ σ ∈ univ, leftRows σ ∈ t := fun σ _ =>
    mem_powersetCard.mpr ⟨subset_univ _, card_leftRows σ⟩
  rw [det_apply, ← sum_fiberwise_of_maps_to hm]
  exact sum_congr rfl fun s hs => (det_restrictLeft X Y s (mem_powersetCard.mp hs).2).symm

end GroupOptimization.GeneralDeltaIP.Intersection.Laplace
