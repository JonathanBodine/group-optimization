import GeneralDeltaChallenges.PathPlacement
import GeneralDeltaIP.Cost.Basic

/-! # The cost of a placement with prescribed differences -/

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Matrix Module BinaryCode
open scoped Classical

private theorem row_cost {r n : ℕ} (F Y : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Binary.codimSum (space F) (space Y) ≤ 2 * (F - Y).rank := by
  have mem (M : Matrix (Fin r) (Fin n) (ZMod 2)) (i : Fin r) :
      M.row i ∈ space M := Submodule.subset_span ⟨i,rfl⟩
  have first : space F ≤ space Y ⊔ space (F - Y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have eq : F.row i = Y.row i + (F - Y).row i := by
      change _ = Y.row i + (F.row i - Y.row i)
      abel
    rw [eq]
    exact Submodule.mem_sup.mpr ⟨_,mem Y i,_,mem (F - Y) i,rfl⟩
  have second : space Y ≤ space F ⊔ space (F - Y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have eq : Y.row i = F.row i - (F - Y).row i := by
      change _ = F.row i - (F.row i - Y.row i)
      abel
    rw [eq]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (mem F i))
      (Submodule.mem_sup_right (mem (F - Y) i))
  have := Submodule.finrank_mono (sup_le first (le_sup_left : space Y ≤ space Y ⊔ space (F - Y)))
  have := Submodule.finrank_mono (sup_le (le_sup_left : space F ≤ space F ⊔ space (F - Y)) second)
  have := Binary.codimSum_add_twice_finrank_inf (space F) (space Y)
  have := Submodule.finrank_sup_add_finrank_inf_eq (space F) (space Y)
  have := Submodule.finrank_sup_add_finrank_inf_eq (space F) (space (F - Y))
  have := Submodule.finrank_sup_add_finrank_inf_eq (space Y) (space (F - Y))
  rw [rank_eq_finrank_span_row]
  change _ ≤ 2 * finrank (ZMod 2) (space (F - Y))
  omega

theorem error_ok : Error := by
  intro r n k p F D P ok Y sol
  have same (j l) (group : P.group j = P.group l) : (F - Y).col j = (F - Y).col l := by
    obtain ⟨iff', eq⟩ := ok j l group
    have eq' : Y.col j - Y.col l = D.col j - D.col l := by
      by_cases inner : j ∈ P.inner
      · rw [sol.2.1 j inner,sol.2.1 l (iff'.mp inner)]
      exact sol.2.2 j l ⟨inner,mt iff'.mpr inner,group⟩
    change F.col j - Y.col j = F.col l - Y.col l
    calc
      _ = (F.col j - F.col l) - (Y.col j - Y.col l) + (F.col l - Y.col l) := by abel
      _ = _ := by rw [eq,eq',sub_self,zero_add]
  have bound : (F - Y).rank ≤ k := by
    rw [rank_eq_finrank_span_cols]
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
    choose rep eq using fun v : ↥(Set.range (F - Y).col) ↦
      (show ∃ j, (F - Y).col j = v.val from v.property)
    have inj : Function.Injective (P.group ∘ rep) := by
      intro v w h
      apply Subtype.ext
      rw [← eq v, ← eq w]
      exact same _ _ h
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  exact ⟨bound, (row_cost F Y).trans (Nat.mul_le_mul_left 2 bound)⟩

end GroupOptimization.GeneralDeltaIP.PathPlacement
