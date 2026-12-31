import GeneralDeltaChallenges.PairRefine
import GeneralDeltaIP.Pair.Cells
import GeneralDeltaIP.GroupFresh.Basic

/-! # The direct sum of domains supported on complementary shores -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair.Presentation

open Function Relations
open scoped Classical

variable {E : Type} {S : Set E} {A B : Space E} {x y : Bits E}

def mask (S : Set E) : Bits E →ₗ[ZMod 2] Bits E where
  toFun z := S.indicator z
  map_add' x y := by funext i; by_cases hi : i ∈ S <;> simp [hi]
  map_smul' c x := by funext i; by_cases hi : i ∈ S <;> simp [hi]

theorem split (sx : support x ⊆ S) (sy : support y ⊆ Sᶜ) :
    mask S (x+y) = x ∧ mask Sᶜ (x+y) = y := by
  have inside (i) (hi : i ∈ S) : y i = 0 := by_contra fun h ↦ sy h hi
  have outside (i) (hi : i ∉ S) : x i = 0 := by_contra fun h ↦ hi (sx h)
  constructor <;> funext i <;> by_cases hi : i ∈ S
  · simp [mask,hi,inside _ hi]
  · simp [mask,hi,outside _ hi]
  · simp [mask,hi,inside _ hi]
  · simp [mask,hi,outside _ hi]

theorem independent (sa : Supported A S) (sb : Supported B Sᶜ) :
    Clique.Independent (A ⊔ B) (shore S) := by
  intro T z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  have read : (shore S ⁻¹' T).indicator (x+y) =
      (if true ∈ T then x else 0) + (if false ∈ T then y else 0) := by
    funext i
    by_cases hi : i ∈ S
    · have off : y i = 0 := by_contra fun h ↦ sb y hy h hi
      by_cases h : true ∈ T <;> simp [Set.indicator,shore,hi,off,h,ite_apply]
    have off : x i = 0 := by_contra fun h ↦ hi (sa x hx h)
    by_cases h : false ∈ T <;> simp [Set.indicator,shore,hi,off,h,ite_apply]
  rw [read]
  apply Submodule.add_mem
  · split
    · exact Submodule.mem_sup_left hx
    exact Submodule.zero_mem _
  split
  · exact Submodule.mem_sup_right hy
  exact Submodule.zero_mem _

theorem elementary (sa : Supported A S) (sb : Supported B Sᶜ)
    {z : Bits E} (hz : Elementary (A ⊔ B) z) :
    Elementary A z ∨ Elementary B z := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz.1
  by_cases zero : x = 0
  · rw [zero,zero_add] at hz ⊢
    exact .inr ⟨hy,hz.2.1,fun u hu ↦ hz.2.2 u (Submodule.mem_sup_right hu)⟩
  have read := split (sa x hx) (sb y hy)
  have sub : support x ⊆ support (x+y) := by
    intro i hi
    have eq : x i + y i = x i := (Set.indicator_of_mem (sa x hx hi) (x+y)).symm.trans
      (congrFun read.1 i)
    exact fun h ↦ hi (eq.symm.trans h)
  have full := hz.2.2 x (Submodule.mem_sup_left hx) zero sub
  have eq : x+y = x := bits_equal (Set.Subset.antisymm full sub)
  rw [eq] at hz ⊢
  exact .inl ⟨hx,zero,fun u hu ↦ hz.2.2 u (Submodule.mem_sup_left hu)⟩

end GroupOptimization.GeneralDeltaIP.Pair.Presentation
