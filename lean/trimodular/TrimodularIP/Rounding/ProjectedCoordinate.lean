import TrimodularIP.Rounding.ZeroDomain

/-! # H descends as a TU coordinate on the projection in Lemma 8.5 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors

open Circuits Sites Sites.Clique Finset Function Representatives Matrix
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}
  {a v x : ι → ℤ}

def centerCopy (m : Fin 4 → ι) (_ : Unit) : ι → ℤ := Pi.single (m 0) (-1)

theorem centerEquation (ha : Shade V m 0 a) {z : ι → ℝ} (hz : z ∈ inside V (cleared m)) :
    graphMap (fun _ : Unit ↦ a) (hide (zeroDomain V a) z) =
      hide (Sum.inl '' zeroDomain V a) (graphMap (centerCopy m) z) := by
  ext i
  cases i with
  | inl i => simp [hide]
  | inr j =>
    have e : realVec (centerCopy m j) = Pi.single (m 0) (-1 : ℝ) := by
      ext i
      simp [centerCopy,Pi.single_apply]
    rw [graphMap_inr,negative_center ha hz,hide_of_notMem _ (by simp),graphMap_inr,e,
      single_dotProduct,neg_one_mul]

theorem graph_eq (ha : Shade V m 0 a) (hadj : ∀ j, j ≠ 0 → ∃ q, PairRay V m 0 j q) :
    graph (project V (zeroDomain V a)) (fun _ : Unit ↦ a) =
      expanded (inside V (cleared m)) (zeroDomain V a) (centerCopy m) := by
  ext x
  rw [graph_mem,expanded,mem_project]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨w,hw,rfl⟩ := mem_project.mp hy
    obtain ⟨z,hz,he⟩ := clearLeaves ha hadj w hw
    refine ⟨_,graphMap_mem _ hz,?_⟩
    rw [← he,centerEquation ha hz]
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := graph_mem.mp hy
    exact ⟨_,hide_mem _ (mem_inside.mp hz).1,centerEquation ha hz⟩

theorem graph_unit (hv : UnitSpace V) (ha : Shade V m 0 a)
    (hadj : ∀ j, j ≠ 0 → ∃ q, PairRay V m 0 j q) :
    UnitSpace (graph (project V (zeroDomain V a)) (fun _ : Unit ↦ a)) := by
  have h : Copies (centerCopy m) := fun _ ↦ .inr ⟨m 0,-1,by decide,rfl⟩
  rw [graph_eq ha hadj]
  exact unit_project (h.unit (unit_inside hv _)) _

end GroupOptimization.TrimodularIP.Neighbors
