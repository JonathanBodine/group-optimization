import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-!
# Consistency and a witness for a rectangular rational system

Select a basis R of the rows of A. On the corresponding right-hand
side use Rᵀ(RRᵀ)⁻¹ and check the original equations. If they were
consistent, this vector satisfies all of them. There is no rank or
dimension promise.
-/

namespace GroupOptimization.GroupSFM

open Polyhedra Matrix

namespace Elimination

variable {p n : ℕ} (A : Mat ℚ p n)

def count := (IP.Greedy.extend A ∅).card

theorem count_eq : count A = A.rank := (IP.Greedy.extend_spec A ∅).2.2

def selected := IP.Greedy.order A ∅ (count_eq A).symm

def compressed := A.submatrix (selected A) id

theorem compressed_independent : LinearIndependent ℚ (compressed A).row :=
  (IP.Greedy.order_spec A ∅ (count_eq A).symm).2

theorem compressed_gram : (compressed A * (compressed A)ᵀ).det ≠ 0 :=
  (IP.Greedy.gram _).mpr (compressed_independent A)

theorem compressed_span :
    Submodule.span ℚ (Set.range (compressed A).row) =
      Submodule.span ℚ (Set.range A.row) := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨selected A i, rfl⟩
  · rw [finrank_span_eq_card (compressed_independent A), Fintype.card_fin,
      ← rank_eq_finrank_span_row, count_eq]

theorem compressed_eq {x y : Vec ℚ n} (he : compressed A *ᵥ x = compressed A *ᵥ y) :
    A *ᵥ x = A *ᵥ y := by
  funext i
  have hm : A.row i ∈ Submodule.span ℚ (Set.range (compressed A).row) :=
    compressed_span A ▸ Submodule.subset_span (Set.mem_range_self i)
  change A.row i ⬝ᵥ x = A.row i ⬝ᵥ y
  refine Submodule.span_induction (p := fun z _ ↦ z ⬝ᵥ x = z ⬝ᵥ y) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨j, rfl⟩
    exact congrFun he j
  · simp
  · intro v w _ _ hv hw
    rw [add_dotProduct, hv, hw, add_dotProduct]
  · intro c v _ hv
    rw [smul_dotProduct, hv, smul_dotProduct]

variable (b : Vec ℚ p)

noncomputable def candidate :=
  (compressed A)ᵀ *ᵥ ((compressed A * (compressed A)ᵀ)⁻¹ *ᵥ (b ∘ selected A))

theorem solve_iff : A *ᵥ candidate A b = b ↔ ∃ x, A *ᵥ x = b := by
  refine ⟨fun h ↦ ⟨_, h⟩, ?_⟩
  rintro ⟨x, rfl⟩
  apply compressed_eq
  rw [candidate, mulVec_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (compressed_gram A)), one_mulVec]
  rfl

end Elimination

namespace Machine.Run

open Elimination

variable {Ω : Type*} {E : Env Ω} {p n r : Ω → ℕ}
  {A : ∀ u, Mat ℚ (p u) (n u)} {b c : ∀ u, Vec ℚ (p u)}
  {R : ∀ u, Fin (r u) → Fin (p u)}

theorem vectorSelect (hb : SP E (fun u ↦ .rats (b u)))
    (hR : SP E (fun u ↦ .indices fun i ↦ (R u i).val)) :
    SP E (fun u ↦ .rats (b u ∘ R u)) := by
  refine hR.len.vector fun D l hi ↦ ?_
  exact (hb.pull l).entry ((hR.pull l).indexAt hi)

theorem linearCandidate (ha : SP E (fun u ↦ .mat (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .rats (b u))) :
    SP E (fun u ↦ .rats (candidate (A u) (b u))) := by
  have hr := ha.greedyOrder (r := fun u ↦ count (A u)) ha.len.empty fun _ ↦ (count_eq _).symm
  refine hr.share fun D l h _ ↦ ?_
  have hi := ((ha.pull l).pickRows h).rowGram.invertQ fun _ ↦ compressed_gram _
  have ht := ((ha.pull l).pickRows h).transposed (hn.pull l)
  exact ht.mulVec (hi.mulVec ((hb.pull l).vectorSelect h))

/-- The flag is true exactly for consistent systems, by
    Elimination.solve_iff. In that case the second output solves the system. -/
theorem linearSolve (ha : SP E (fun u ↦ .mat (A u)))
    (hn : SP E (fun u ↦ .idx (n u))) (hb : SP E (fun u ↦ .rats (b u))) :
    SP E (fun u ↦ .pair (.bit (decide (A u *ᵥ candidate (A u) (b u) = b u)))
      (.rats (candidate (A u) (b u)))) := by
  refine (ha.linearCandidate hn hb).share fun D l hx _ ↦ ?_
  exact (((ha.pull l).mulVec hx).vectorEq (hb.pull l)).both hx

end Machine.Run

end GroupOptimization.GroupSFM
