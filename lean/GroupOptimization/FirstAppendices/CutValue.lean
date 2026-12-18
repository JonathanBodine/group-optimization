module

public import GroupOptimization.FirstAppendices.Closure

/-!
# The optimum at residue one

Every source side competitive with the singleton source obeys all
implications. Its groups therefore have size a multiple of six,
and the sum of their weights is bounded by the reward bonuses on
the ground set.
-/

@[expose] public section

namespace GroupOptimization.Witt.Cut

open Finset Undirected

/-- Proposition A.2. A closure earns 17 for each selected group of six auxiliary
vertices and pays one for each selected original vertex. The terminals have weight zero. -/
def score (A : Finset Node) : ℤ :=
  -((ground A).card : ℤ) + ∑ i ∈ groups A, (weight i : ℤ)

theorem representation : Encodes s t score := by
  have orig_cost : Encodes s t (fun A ↦ -((ground A).card : ℤ)) := by
    have h := Encodes.sum (univ : Finset Point)
      (fun x A ↦ if orig x ∈ A then (-1 : ℤ) else 0) (fun x _ ↦ loss s t (orig x))
    exact h.congr fun A _ ↦ by rw [← sum_filter]; simp [ground]
  have aux_cost : Encodes s t (fun A ↦ ∑ i ∈ groups A, (weight i : ℤ)) := by
    have h := Encodes.sum (univ : Finset Index)
      (fun i A ↦ if aux i 0 ∈ A then (weight i : ℤ) else 0)
      (fun i _ ↦ gain s t (aux i 0) (weight i))
    exact h.congr fun A _ ↦ by rw [← sum_filter]; rfl
  exact orig_cost.add aux_cost

def Realization (edges : List (Edge Node)) (k : ℤ) :=
  ∀ A, s ∈ A → t ∉ A →
    (Valid A → value edges A = k - 2 * score A) ∧ (value edges A ≤ k → Valid A)

theorem realized : ∃ edges k, Realization edges k := by
  refine realize representation Rule ((∑ i, weight i) + 1) fun A ↦ ?_
  have h : (∑ i ∈ groups A, (weight i : ℤ)) ≤ ∑ i, (weight i : ℤ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by omega)
  unfold score
  push_cast
  omega

variable {edges : List (Edge Node)} {k : ℤ} {A : Finset Node}

theorem Valid.bound (h : Valid A) : score A ≤ reward (ground A) := by
  apply add_le_add le_rfl
  calc
    _ = ∑ i ∈ groups A, bonus (ground A) i :=
      sum_congr rfl fun _ hi ↦ (show bonus (ground A) _ = _ from ite_eq_left (h.force hi)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ bonus_nn _ _)

theorem Valid.zero (h : Valid A) (hs : s ∈ A) (ht : t ∉ A) (hz : ground A = ∅) :
    A = {s} := by
  have he : groups A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (forced_nonempty i).ne_empty (subset_empty.mp (hz ▸ h.force hi))
  exact (h.rebuild hs ht).symm.trans (by rw [hz,he,side_empty])

theorem Realization.base (h : Realization edges k) : value edges {s} = k := by
  have hv : Valid {s} := side_empty ▸ side_valid (X := ∅) (Y := ∅) (by simp)
  have hz : score {s} = 0 := by rw [← side_empty]; simp [score]
  rw [(h _ (mem_singleton_self s) (by simp [s,t])).1 hv,hz]
  ring

theorem Realization.exact (h : Realization edges k)
    (hs : s ∈ A) (ht : t ∉ A) (hc : A.card % 6 = 1)
    (hl : value edges A ≤ k) : A = {s} := by
  obtain ⟨he,hv⟩ := h _ hs ht
  have ha := hv hl
  apply ha.zero hs ht
  by_contra hn
  have hm := side_count (ground A) (groups A)
  rw [ha.rebuild hs ht] at hm
  have hg : (ground A).card % 6 = 0 := by omega
  have hneg := ha.bound.trans_lt (negative hn hg)
  rw [he ha] at hl
  omega

end GroupOptimization.Witt.Cut
