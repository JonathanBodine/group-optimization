import GeneralDeltaChallenges.RelationOpening
import GeneralDeltaIP.GroupLiteral.Basic
import GeneralDeltaIP.Binary.Metric

/-! # Freeing parities adds at most the codimension of the code -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {M J I : Type} [Fintype M] [Fintype J] [Fintype I]

theorem free_rank (A : Space J) (C : Space I)
    (u : Bits M →ₗ[ZMod 2] Bits J) (v : Bits M →ₗ[ZMod 2] Bits I)
    (incl : ∀ z, v z ∈ C → u z ∈ A) :
    finrank (ZMod 2) ↥(A ⊔ LinearMap.range u) + finrank (ZMod 2) C ≤
      finrank (ZMod 2) A + Fintype.card I := by
  let k := C.mkQ.comp v
  have overlap : (LinearMap.ker k).map u ≤ A ⊓ LinearMap.range u := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨incl z ((Submodule.Quotient.mk_eq_zero C).mp (LinearMap.mem_ker.mp hz)),z,rfl⟩
  have := Submodule.finrank_mono overlap
  have := Submodule.finrank_sup_add_finrank_inf_eq A (LinearMap.range u)
  have := finrank_map_add_finrank_inf_ker (LinearMap.ker k) u
  have := Submodule.finrank_mono (inf_le_right :
    LinearMap.ker k ⊓ LinearMap.ker u ≤ LinearMap.ker u)
  have := u.finrank_range_add_finrank_ker
  have := k.finrank_range_add_finrank_ker
  have := (LinearMap.range k).finrank_le
  have codim := C.finrank_quotient_add_finrank
  rw [finrank_pi] at codim
  omega

end GroupOptimization.GeneralDeltaIP.Relations
