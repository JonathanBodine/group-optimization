import GeneralDeltaChallenges.PortMake
import GeneralDeltaIP.SignRegular.Results

/-! The residual rows complement the smaller space by clearing its pivot coordinates. -/

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Matrix Module BinaryCode

theorem extra_ok : Extra := by
  intro q p n A B le
  have proj (i : Fin p) : B i ᵥ* table A ∈ space A := by
    rw [← (sweep A).2, mem_space_iff]
    exact ⟨B i,rfl⟩
  have join : space A ⊔ space (extra A B) = space B := by
    apply le_antisymm
    · refine sup_le le (Submodule.span_le.mpr ?_)
      rintro _ ⟨i,rfl⟩
      exact (space B).sub_mem (show B i ∈ space B from Submodule.subset_span ⟨i,rfl⟩)
        (le (proj i))
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,proj i,(extra A B) i,
      Submodule.subset_span ⟨i,rfl⟩,add_sub_cancel _ _⟩
  have zero (z) (hz : z ∈ space (extra A B)) (i) : z (order A i) = 0 := by
    obtain ⟨c,rfl⟩ := (mem_space_iff _ _).mp hz
    have hit : order A i ∈ pivots (table A) := (keys A).orderEmbOfFin_mem rfl i
    have vanish (j : Fin p) : extra A B j (order A i) = 0 := by
      change B j (order A i) - (B j ᵥ* table A) (order A i) = 0
      rw [(sweep A).1.read_pivot _ hit,sub_self]
    simp [vecMul,dotProduct,vanish]
  have apart : Disjoint (space A) (space (extra A B)) := by
    refine Submodule.disjoint_def.mpr fun z ha he ↦ ?_
    exact congrArg Subtype.val ((SignTable.order_bijective A).1
      (a₁ := ⟨z,ha⟩) (a₂ := 0) (funext (zero z he)))
  refine ⟨join, apart, zero, ?_⟩
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (space A) (space (extra A B))
  rw [join, apart.eq_bot,finrank_bot,add_zero] at dim
  rw [(basisResult _).2.2.2, ← rank_space, add_comm]
  exact dim.symm

end GroupOptimization.GeneralDeltaIP.PortChart
