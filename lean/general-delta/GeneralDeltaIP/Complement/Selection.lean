import GeneralDeltaIP.Complement.Basic

/-! # Independence and span of the extended block

The independence of the initial block permits a single greedy pass.
Its output mask spans every scanned row. Reindexing the selected
rows leaves this span unchanged.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Complement

open Matrix IP.Greedy

variable {n p q : ℕ} (H : Matrix (Fin p) (Fin n) ℤ) (K : Matrix (Fin q) (Fin n) ℤ)

def retained : Finset (Fin (p+q)) :=
  scan (overQ (stack H K)) (List.finRange (p+q)) (initial p q)

def extra : Matrix (Fin (added (retained H K)).card) (Fin n) ℤ :=
  K.submatrix ((added (retained H K)).orderEmbOfFin rfl) id

theorem selected_rows :
    (overQ (stack H (extra H K))).row =
      (overQ (stack H K)).row ∘ indices (retained H K) := by
  rw [rows,rows]
  funext i
  cases i using Fin.addCases <;>
    simp only [Function.comp_apply,indices,Fin.append_left,Fin.append_right]
  rfl

theorem correct (h : LinearIndependent ℚ (overQ H).row) : Additional H K (extra H K) := by
  obtain ⟨incl,_,indep,spans⟩ := scan_spec (overQ (stack H K)) (List.finRange (p+q))
    (S := initial p q) (initial_independent H K h)
  have range : Set.range (indices (retained H K)) = (retained H K : Set (Fin (p+q))) :=
    indices_range incl
  refine ⟨⟨_,rfl⟩,?_,?_⟩
  · rw [selected_rows,← linearIndepOn_range_iff (indices_injective _),range]
    exact indep
  · rw [← stack_space H K]
    change Submodule.span ℚ (Set.range (overQ (stack H (extra H K))).row) =
      Submodule.span ℚ (Set.range (overQ (stack H K)).row)
    rw [selected_rows,Set.range_comp,range]
    apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact spans i (List.mem_finRange i)

end GroupOptimization.GeneralDeltaIP.Gain.Complement
