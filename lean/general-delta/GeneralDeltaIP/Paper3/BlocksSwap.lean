import GeneralDeltaIP.Paper3.BlocksPaths
import GeneralDeltaIP.Paper3.BlocksBasis

/-!
# Triangular basis exchanges on a shortest augmenting path
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test


variable {K E I : Type} [Field K] [Fintype E]
    {P H X S T : Set E} {M : Matrix I E K}
    {a b : E → E → K} {n : ℕ} {p c : ℕ → E} {y : E}

def removed (n : ℕ) (p : ℕ → E) := Set.range fun i : Fin (n+1) ↦ p i.val
def replacements (n : ℕ) (c : ℕ → E) := Set.range fun i : Fin n ↦ c (i.val+1)
def swapSet (H : Set E) (n : ℕ) (p c : ℕ → E) :=
  (H \ removed n p) ∪ replacements n c

namespace Shortest

variable (h : Shortest P H X a b y n p c)
include h

theorem gains_one :
    (swapSet H n p c).ncard + 1 ≤ H.ncard := by
  have sub : removed n p ⊆ H := by
    rintro _ ⟨i,rfl⟩
    exact h.pins _ (by omega)
  have old : (removed n p).ncard = n+1 := by
    unfold removed
    rw [← Set.image_univ, Set.ncard_image_of_injective _ h.distinct, Set.ncard_univ,Nat.card_fin]
  have new : (replacements n c).ncard ≤ n := by
    unfold replacements
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_fin])
  have cnt := Set.ncard_sdiff_add_ncard_of_subset sub
  have few := Set.ncard_union_le (H \ removed n p) (replacements n c)
  unfold swapSet
  omega

theorem span_left (co : Coeff M (H ∪ S) a) (span : cols M (H ∪ S) = ⊤) :
    cols M (swapSet H n p c ∪ insert (c 0) S) = ⊤ := by
  let V := cols M (swapSet H n p c ∪ insert (c 0) S)
  have inbound (i : ℕ) (hi : i ≤ n) : M.col (c i) ∈ V := by
    apply col_mem
    cases i with
    | zero => exact Or.inr (Set.mem_insert _ _)
    | succ j => exact Or.inl (Or.inr ⟨⟨j,by omega⟩,rfl⟩)
  have recover (i : ℕ) (hi : i ≤ n) : M.col (p i) ∈ V := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      refine co.solve (Or.inl (h.pins _ hi)) (inbound _ hi) (h.left _ hi) ?_
      intro x hx nz ne
      rcases hx with hx|hx
      · by_cases used : x ∈ removed n p
        · obtain ⟨j,rfl⟩ := used
          have ij : j.val < i := by
            rcases lt_trichotomy j.val i with lt|eq|gt
            · exact lt
            · exact (ne (congrArg p eq)).elim
            exact (nz (h.left_zero gt (by omega))).elim
          exact ih _ ij (by omega)
        exact col_mem (Or.inl (Or.inl ⟨hx,used⟩))
      exact col_mem (Or.inr (Set.mem_insert_of_mem _ hx))
  apply eq_top_iff.mpr
  rw [← span]
  apply cols_le
  rintro x (hx|hx)
  · by_cases used : x ∈ removed n p
    · obtain ⟨j,rfl⟩ := used
      exact recover _ (by omega)
    exact col_mem (Or.inl (Or.inl ⟨hx,used⟩))
  exact col_mem (Or.inr (Set.mem_insert_of_mem _ hx))

theorem span_right (co : Coeff M (H ∪ T) b) (span : cols M (H ∪ T) = ⊤) :
    cols M (swapSet H n p c ∪ insert y T) = ⊤ := by
  let V := cols M (swapSet H n p c ∪ insert y T)
  have outbound (i : ℕ) (hi : i ≤ n) : M.col (c (i+1)) ∈ V := by
    apply col_mem
    rcases hi.eq_or_lt with eq|lt
    · rw [eq,h.finish]
      exact Or.inr (Set.mem_insert _ _)
    exact Or.inl (Or.inr ⟨⟨i,lt⟩,rfl⟩)
  have recover (r i : ℕ) (hi : i ≤ n) (cnt : i + r = n) : M.col (p i) ∈ V := by
    induction r using Nat.strong_induction_on generalizing i with
    | ind r ih =>
      refine co.solve (Or.inl (h.pins _ hi)) (outbound _ hi) (h.right_all _ hi) ?_
      intro x hx nz ne
      rcases hx with hx|hx
      · by_cases used : x ∈ removed n p
        · obtain ⟨j,rfl⟩ := used
          have ij : i < j.val := by
            rcases lt_trichotomy i j.val with lt|eq|gt
            · exact lt
            · exact (ne (congrArg p eq.symm)).elim
            exact (nz (h.right_zero gt hi)).elim
          exact ih (n-j.val) (by omega) _ (by omega) (by omega)
        exact col_mem (Or.inl (Or.inl ⟨hx,used⟩))
      exact col_mem (Or.inr (Set.mem_insert_of_mem _ hx))
  apply eq_top_iff.mpr
  rw [← span]
  apply cols_le
  rintro x (hx|hx)
  · by_cases used : x ∈ removed n p
    · obtain ⟨j,rfl⟩ := used
      exact recover (n-j.val) _ (by omega) (by omega)
    exact col_mem (Or.inl (Or.inl ⟨hx,used⟩))
  exact col_mem (Or.inr (Set.mem_insert_of_mem _ hx))

theorem augment [Fintype I] {m : ℕ} (w : Witness M P S T m H)
    (ca : Coeff M (H ∪ S) a) (cb : Coeff M (H ∪ T) b)
    (newA : c 0 ∉ S) (newB : y ∉ T) :
    Witness M P (insert (c 0) S) (insert y T) (m+1) (swapSet H n p c) := by
  have span := h.span_left ca w.first
  have size : (insert (c 0) S).ncard = m+1 := by
    rw [Set.ncard_insert_of_notMem newA,w.a]
  refine ⟨?_,size,by rw [Set.ncard_insert_of_notMem newB,w.b],?_,span,h.span_right cb w.second⟩
  · rintro x (hx|⟨i,rfl⟩)
    · exact w.inside hx.1
    exact h.middle _ i.isLt
  have lo := (spanning_size _ span).trans (Set.ncard_union_le _ _)
  have hi := h.gains_one
  have eq := w.size
  omega

end Shortest

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
