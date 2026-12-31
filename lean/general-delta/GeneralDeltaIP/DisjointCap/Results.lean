import GeneralDeltaIP.DisjointCap.Upper
import GeneralDeltaIP.Cap.Descent

/-! # Multiplicativity of the cap on disjoint coordinate sets

On a disjoint sum, the projection and complementary section recover
the two factors. Thus cap descent gives the reverse inequality to the
block determinant estimate.
-/

namespace GroupOptimization.GeneralDeltaIP.Cap

open Binary

theorem disjointCap : DisjointCap := by
  intro ι _ S _ _ U V
  classical
  apply le_antisymm
  · rw [← Replication.rho_copies (Equiv.Set.sumCompl S).surjective, copies_cutSum]
    exact DisjointCap.upper U V
  have left : sectionSpace (cutSum S U V) S = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,_,rfl⟩ := mem_sectionSpace.mp hx
      exact (mem_cutSum.mp hy).1
    intro hx
    obtain ⟨y,hz,he⟩ := exists_zero_extension S x
    refine mem_sectionSpace.mpr ⟨y,mem_cutSum.mpr ⟨?_,?_⟩,hz,he⟩
    · rwa [he]
    rw [hz]
    exact V.zero_mem
  have right : project (cutSum S U V) Sᶜ = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_project.mp hx
      exact (mem_cutSum.mp hy).2
    intro hx
    obtain ⟨y,hz,he⟩ := exists_zero_extension Sᶜ x
    rw [compl_compl] at hz
    refine mem_project.mpr ⟨y,mem_cutSum.mpr ⟨?_,?_⟩,he⟩
    · rw [hz]
      exact U.zero_mem
    rwa [he]
  simpa only [left,right,mul_comm] using rho_project_mul_section_le (cutSum S U V) S

end GroupOptimization.GeneralDeltaIP.Cap
