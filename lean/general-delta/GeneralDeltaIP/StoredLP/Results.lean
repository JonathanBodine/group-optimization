import GeneralDeltaChallenges.StoredLP
import GeneralDeltaIP.PriceLP.Results
import GeneralDeltaIP.Cutting.Count

/-! # Feasibility of the price inequalities retained so far -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Polyhedra GroupSFM.Machine GroupConstrainedIP

variable {N h r : ℕ} {G : Type} (P : Fiber N h r G) (c : Fin N → ℤ) (V : ℤ)
  (xs : List (Fin N → ℤ))

theorem Fiber.rows_iff (p : Fin r → ℚ) :
    overQ (P.rows xs) *ᵥ p ≤ intVec ℚ (bounds c V xs) ↔ ∀ x ∈ xs, P.Cut c V x p := by
  have hh (i : Fin xs.length) :
      (overQ (P.rows xs) *ᵥ p) i ≤ intVec ℚ (bounds c V xs) i ↔ P.Cut c V (xs.get i) p := by
    change (∑ j, (((P.W *ᵥ xs.get i) j - P.t j : ℤ) : ℚ) * p j) ≤
      ((c ⬝ᵥ xs.get i - V : ℤ) : ℚ) ↔ _
    simp only [Int.cast_sub,Cut]
    rw [le_sub_iff_add_le',show
      (∑ j, (((P.W *ᵥ xs.get i) j : ℚ) - P.t j) * p j) =
      ∑ j, p j * (((P.W *ᵥ xs.get i) j : ℚ) - P.t j) from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm ..]
  constructor
  · intro h x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact (hh i).mp (h i)
  · exact fun h i ↦ (hh i).mpr (h _ (List.get_mem ..))

theorem Fiber.row_size {M : ℕ} {I : Box N}
    (hx : ∀ x ∈ xs, I.Contains x) (hw : ∀ i j, |P.W i j| ≤ (M : ℤ))
    (ht : ∀ i, |P.t i| ≤ ((N*M : ℕ) : ℤ)) (i : Fin xs.length) (j : Fin r) :
    ((P.rows xs) i j).natAbs.size ≤ (2*N*M).size := by
  apply Nat.size_le_size
  have hu := abs_le.mp ((hx _ (List.get_mem xs i)).gain_le hw j)
  have hl := abs_le.mp (ht j)
  change ((P.W *ᵥ xs.get i) j - P.t j).natAbs ≤ _
  rw [mul_assoc]
  omega

theorem storedLP : StoredLP := by
  obtain ⟨code,d,e,h⟩ := priceLP
  refine ⟨code,d,e,?_⟩
  intro N m r G P M c V xs I hx hw ht B
  have hr := h xs.length r B (P.rows xs) (bounds c V xs) (P.row_size xs hx hw ht)
  have he : priceReply (P.rows xs) (bounds c V xs) = P.testReply c V xs := by
    funext out
    simp only [priceReply,Fiber.testReply,Fiber.rows_iff]
  rwa [he] at hr

end GroupOptimization.GeneralDeltaIP.Gain
