import TrimodularIP.Rounding.Alon
import TrimodularIP.Rounding.DegreeBound
import TrimodularIP.Rounding.Turan

/-! # Lemma 8.7 by the two average-degree regimes -/
set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP
open Finset Real LocalCounting
open scoped Classical
variable {ι : Type*} [Fintype ι]

/-- The upper bound on the mean degree from the two colors of each
neighborhood. Valid with any upper bound on the independence number. -/
theorem LocalCounting.meanDegree_le_double {G : SimpleGraph ι} (hloc : LocallyBipartite G)
    {A : ℕ} (hmax : ∀ S : Finset ι, G.IsIndepSet (S : Set ι) → S.card ≤ A) :
    meanDegree G ≤ 2 * (A : ℝ) := by
  unfold meanDegree
  by_cases hn : Fintype.card ι = 0
  · simp [hn]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn : (0 : ℝ) < Fintype.card ι)).mpr
  calc
    _ ≤ ∑ _ : ι, 2 * (A : ℝ) := sum_le_sum fun v _ ↦ degree_le_double hloc hmax v
    _ = _ := by simp [mul_comm]

/-- Lemma 8.7 with the manuscript's Turán and Alon estimates at the threshold
`t^3 = m`. We supply the needed bipartite case of Alon's bound in Lean. -/
theorem independentSetViaDegree (G : SimpleGraph ι) (hloc : LocallyBipartite G) :
    ∃ S : Finset ι, G.IsIndepSet (S : Set ι) ∧ (Nonempty ι → S.Nonempty) ∧
      √((Fintype.card ι : ℝ) * Real.log (2 * Fintype.card ι)) ≤ 16 * S.card := by
  let sets := (univ : Finset ι).powerset.filter fun S : Finset ι ↦ G.IsIndepSet (S : Set ι)
  have mem (S : Finset ι) : S ∈ sets ↔ G.IsIndepSet (S : Set ι) := by
    simp [sets]
  have hn : sets.Nonempty := ⟨∅, (mem ∅).mpr (by simp)⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image sets card hn
  have ha : ∀ T : Finset ι, G.IsIndepSet (T : Set ι) → T.card ≤ S.card :=
    fun T hT ↦ hmax T ((mem T).mpr hT)
  have ne : Nonempty ι → S.Nonempty := by
    rintro ⟨x⟩
    have hx : G.IsIndepSet (({x} : Finset ι) : Set ι) := by simp
    exact card_pos.mp ((by simp : 0 < ({x} : Finset ι).card).trans_le (ha _ hx))
  refine ⟨S, (mem S).mp hS, ne, ?_⟩
  by_cases h : Nonempty ι
  · have hm : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
    have hp : (1 : ℝ) ≤ S.card := by exact_mod_cast (ne h).card_pos
    have ht : 0 ≤ meanDegree G :=
      div_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact via_average hm ht hp (meanDegree_le_double hloc ha) (turan_average G ha)
      (alon_average hloc ha)
  · have : IsEmpty ι := not_nonempty_iff.mp h
    simp

end GroupOptimization.TrimodularIP
