import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Matrix Shared.Clique

variable {E M J : Type} [Fintype M] [Fintype E] [Fintype J]

def spanningCliques_aux_rows (A : Matrix M E 𝔽₂) :=
  LinearMap.range A.vecMulLinear

omit [Fintype E] in
theorem spanningCliques_aux_shows (A : Matrix M E 𝔽₂) :
    Shows (spanningCliques_aux_rows A) A := by
  intro z
  exact ⟨fun ⟨v, eq⟩ ↦ ⟨v, fun e ↦ congrFun eq.symm e⟩,
    fun ⟨v, eq⟩ ↦ ⟨v, (funext eq).symm⟩⟩

theorem spanningCliques_aux_distance (A B : Matrix M E 𝔽₂) (W : BinarySpace M)
    (he : ∀ e, A.col e - B.col e ∈ W) :
    dist (spanningCliques_aux_rows A) (spanningCliques_aux_rows B) ≤ finrank 𝔽₂ W := by
  let R := spanningCliques_aux_rows (A - B)
  have bound : finrank 𝔽₂ R ≤ finrank 𝔽₂ W := by
    unfold R spanningCliques_aux_rows
    rw [range_vecMulLinear, ← rank_eq_finrank_span_row, rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨e, rfl⟩; exact he e))
  have l : spanningCliques_aux_rows A ≤ spanningCliques_aux_rows B ⊔ R := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨v, rfl⟩, _, ⟨v, rfl⟩, by
      simp only [vecMulLinear_apply, vecMul_sub]; abel⟩
  have r : spanningCliques_aux_rows B ≤ spanningCliques_aux_rows A ⊔ R := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨v, rfl⟩, _, R.neg_mem ⟨v, rfl⟩, by
      simp only [vecMulLinear_apply, vecMul_sub]; abel⟩
  have aux {U V : BinarySpace E} (h : U ≤ V ⊔ R) : Binary.deficit U V ≤ finrank 𝔽₂ W := by
    refine (Binary.deficit_mono h _).trans ?_
    rw [Binary.deficit_eq_sup, sup_assoc, sup_comm R V, ← sup_assoc, sup_idem]
    have := Submodule.finrank_sup_add_finrank_inf_eq V R
    omega
  rw [dist_eq, Binary.distance_eq_max_deficit]
  exact max_le (aux l) (aux r)

end
end GroupOptimization.DeltaModularIP
end
