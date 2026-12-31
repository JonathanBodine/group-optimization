import GeneralDeltaIP.Separation.Read
import GeneralDeltaIP.Replication.Read

/-! # Selecting all shared coordinates on one shore

The restriction to the right labels is injective after clearing. Its
binary image therefore has full dimension, so saturation of the rational
image contributes no additional words. Choose a chart on this image.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Separation

open Module Replication Saturation

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Any list of labels determining the binary word contains a coordinate
basis suitable for normalizing the rational space. -/
theorem choose_on_labels (L : Submodule ℚ (X → ℚ)) {t : ℕ} (hd : finrank ℚ L = t)
    (f : Y → X) (hf : Set.InjOn (read (ZMod 2) f) (↑(modTwo L))) :
    ∃ H : Fin t → Y, OddChart.At L (f ∘ H) := by
  have hk : modTwo L ⊓ LinearMap.ker (read (ZMod 2) f) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact hf hx.1 (modTwo L).zero_mem ((LinearMap.mem_ker.mp hx.2).trans (map_zero _).symm)
  have hd₂ := Binary.finrank_map_add_finrank_inf_ker (modTwo L) (read (ZMod 2) f)
  rw [hk, finrank_bot, add_zero, finrank_modTwo, hd] at hd₂
  have he : copies (modTwo L) f = modTwo (copies L f) := by
    apply Submodule.eq_of_le_of_finrank_le (copies_modTwo_le f L)
    rw [finrank_modTwo, copies, copies, hd₂, ← hd]
    exact Submodule.finrank_map_le _ _
  have hdim : finrank ℚ (copies L f) = t := by
    rw [← finrank_modTwo, ← he]
    exact hd₂
  obtain ⟨H, hH⟩ := OddChart.choose (copies L f) hdim
  have htop := (reads_of_chart hH).2
  rw [← he] at htop
  refine ⟨H, OddChart.atBasis L hd _ ?_⟩
  change copies (modTwo L) (f ∘ H) = ⊤
  rw [← copies_comp (modTwo L) f H]
  exact htop

theorem select (L : Submodule ℚ (X ⊕ Y → ℚ)) {t p q : ℕ} (I : Fin p → X) (J : Fin q → Y)
    (h : Exact L) (hp : finrank ℚ (left L) = p) (hq : finrank ℚ (right L) = q)
    (ht : finrank ℚ L = p + q + t) (hI : OddChart.At (left L) I) (hJ : OddChart.At (right L) J) :
    finrank ℚ (cleared L I J) = t ∧ modTwo (cleared L I J) = cleared (modTwo L) I J ∧
      ∃ H : Fin t → Y, OddChart.At (cleared L I J) (Sum.inr ∘ H) := by
  obtain ⟨hd, he⟩ := clear L I J h hp hq ht hI hJ
  refine ⟨hd, he, choose_on_labels _ hd Sum.inr ?_⟩
  rw [he]
  exact injOn_inr L I J h hI

end GroupOptimization.GeneralDeltaIP.Separation
