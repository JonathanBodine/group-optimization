import GeneralDeltaChallenges.PortExpand
import GeneralDeltaIP.PortLinks.Results

/-! # Expanding replicated signed readings to a wing representation -/

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Matrix PortMinor Replication

private theorem copies_space {R L J : Type} (M : Matrix R L ℚ) (d : J → L) :
    copies (Display.space M) d = Display.space (M.submatrix id d) := by
  rw [copies,Display.space,Submodule.map_span,← Set.range_comp]
  rfl

theorem signedOf (asm : Assemble) (ex : Expand) : Signed := by
  classical
  intro I Y _ _ E _ p D n N q t valid A σ e ok simple packing
  let M := (A.map (Int.castRingHom ℚ))ᵀ.submatrix id σ
  have space : copies (Actual.readings ℚ A) σ = Display.space M :=
    copies_space (A.map (Int.castRingHom ℚ))ᵀ σ
  rw [space] at ok ⊢
  obtain ⟨good,eq⟩ := asm valid M ok
  have shows : PortLinks.shows (parts D M) (plain M) A σ := by
    intro i j
    rw [eq]
    rfl
  rw [← ex M,copies_space]
  exact PortLinks.represent _ _ A σ e shows good simple packing

end GroupOptimization.GeneralDeltaIP.PortMap
