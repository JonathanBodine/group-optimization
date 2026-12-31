import GeneralDeltaChallenges.RepairRows
import GeneralDeltaIP.RepairBasics.Results

/-! # Reading row combinations on a square of columns -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block
open scoped Classical

theorem columnTest : ColumnTest := by
  intro I _ f R A square x hx zero
  have image : f '' A = Set.range (fun j : A ↦ f j.val) := by
    ext y
    exact ⟨fun ⟨j,hj,eq⟩ ↦ ⟨⟨j,hj⟩,eq⟩,fun ⟨j,eq⟩ ↦ ⟨j,j.property,eq⟩⟩
  rw [rows,image,Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c,hc⟩ := hx
  -- The coefficients define a functional on columns supported on A.
  let L : Bits I →ₗ[ZMod 2] ZMod 2 :=
    ∑ j : A, c j • (LinearMap.proj j.val : Bits I →ₗ[ZMod 2] ZMod 2)
  have eval (z) : L z = ∑ j : A, c j * z j.val := by
    simp [L,LinearMap.sum_apply]
  have value (i) : x i = L (col f i) := by
    rw [eval,← hc]
    erw [Finset.sum_apply]
    rfl
  have vanish : rows (col f) R ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact LinearMap.mem_ker.mpr ((value i).symm.trans (zero i hi))
  funext i
  obtain ⟨y,hy,eq⟩ := square.1.2 (col f i)
  rw [value,eval]
  have h := LinearMap.mem_ker.mp (vanish hy)
  rw [eval] at h
  exact (Finset.sum_congr rfl fun j _ ↦ congrArg (c j * ·) (eq j j.property).symm).trans h

theorem rowsApart_of_sections (sec : RowsSection) : RowsApart := by
  intro I _ U D f idRows A ha B hb _ R square x hx zero
  obtain ⟨mem,off⟩ := mem_cut.mp hx
  rw [(sec U D f idRows _ (Set.union_subset ha hb)).1] at mem
  obtain ⟨hu,pins⟩ := mem_cut.mp mem
  apply columnTest f R A square x _ off
  rw [(sec U D f idRows A ha).1]
  refine mem_cut.mpr ⟨hu,fun i hi ↦ ?_⟩
  by_cases hit : i ∈ B
  · exact zero i hit
  exact pins i ⟨hi.1,fun h ↦ h.elim hi.2 hit⟩

end GroupOptimization.GeneralDeltaIP.PairRepair
