import GeneralDeltaChallenges.CellEdges
import GeneralDeltaIP.Binary.CutOrder

/-! # Local edges on cell projections

Internal four-connectivity and the size of the complement force each
cell projection to have codimension at most one. Zero extension recovers
the cell's contribution to the original map.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair.CellGraph

open Binary Function Module
open scoped Classical

variable {ι V C : Type}

private def pad (S : Set ι) : (S → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun x i := if h : i ∈ S then x ⟨i,h⟩ else 0
  map_add' x y := by funext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' a x := by funext i; by_cases h : i ∈ S <;> simp [h]

private theorem restore (S : Set ι) (x : ι → ZMod 2) :
    pad S (restrictCoords (ZMod 2) S x) = S.indicator x := by
  funext i
  by_cases h : i ∈ S <;> simp [pad,h]

variable [Fintype ι] [Fintype V] {A : Submodule (ZMod 2) (ι → ZMod 2)}
    {tag : ι → C} {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}

private theorem codim {J : Submodule (ZMod 2) (ι → ZMod 2)}
    (h : InternalFour J) (le : J ≤ A) (big : 6 ≤ Fintype.card ι)
    (S : Set ι) (size : Nat.card S ≤ 3) :
    Fintype.card S ≤ finrank (ZMod 2) (project A S) + 1 := by
  have low := (h.2 S).1
  have high := (cutOrder_le_finrank_project J S).trans
    (Submodule.finrank_mono (project_mono le S))
  have total := Set.ncard_add_ncard_compl S
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ι)] at total
  rw [← Nat.card_eq_fintype_card]
  omega

theorem onCell (localEdges : LocalEdges) (cells : Cells A tag f)
    (h : InternalFour (A ⊓ LinearMap.ker f)) (big : 6 ≤ Fintype.card ι)
    (c : C) (size : Nat.card ↥(tag ⁻¹' {c}) ≤ 3) :
    ∃ (r : (ι → ZMod 2) →ₗ[ZMod 2] (ZMod 2))
      (g : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
      (∀ x, r x = 0 ↔ (tag ⁻¹' {c}).indicator x ∈ A) ∧
      (∀ x ∈ A, g x = f ((tag ⁻¹' {c}).indicator x)) ∧
      (∀ i, tag i ≠ c → r (Pi.single i 1) = 0 ∧ g (Pi.single i 1) = 0) ∧
      ∀ i, tag i = c → Nat.card (support (g (Pi.single i 1))) +
        (if r (Pi.single i 1) = 0 then 0 else 1) ≤ 2 := by
  let S : Set ι := tag ⁻¹' {c}
  let q := restrictCoords (ZMod 2) S
  have inside (y) (hy : y ∈ project A S) : pad S y ∈ A ∧ support (pad S y) ⊆ S := by
    obtain ⟨x,hx,rfl⟩ := mem_project.mp hy
    rw [restore]
    exact ⟨cells.1 {c} _ hx,Set.support_indicator_subset⟩
  obtain ⟨W,hw,cover⟩ := cells.2.2 c
  have num : Fintype.card S ≤ 3 := by rw [← Nat.card_eq_fintype_card]; exact size
  obtain ⟨r,g,ker,read,edge⟩ := localEdges (project A S) (f.comp (pad S)) W num
    (codim h inf_le_left big S size) hw
    (fun y hy ↦ cells.2.1 _ (inside y hy).1)
    (fun y hy ↦ cover _ (inside y hy).1 (inside y hy).2)
  refine ⟨r.comp q,g.comp q,?_,?_,?_,?_⟩
  · intro x
    change r (q x) = 0 ↔ S.indicator x ∈ A
    rw [← LinearMap.mem_ker,← ker,← restore]
    refine ⟨fun hx ↦ (inside _ hx).1,fun hx ↦ mem_project.mpr ⟨_,hx,?_⟩⟩
    funext j
    simp [q,pad,j.property]
  · intro x hx
    change g (q x) = f (S.indicator x)
    rw [read _ (mem_project.mpr ⟨x,hx,rfl⟩),LinearMap.comp_apply]
    exact congrArg f (restore S x)
  · intro i hi
    have zero : q (Pi.single i 1) = 0 := by
      funext j
      have ne : j.val ≠ i := fun he ↦ hi (he ▸ (show tag j.val = c from j.property))
      simp [q,ne]
    simp [zero]
  intro i hi
  let _ : DecidableEq S := fun a b ↦ Classical.propDecidable (a = b)
  let j : S := ⟨i,hi⟩
  have one : q (Pi.single i 1) = Pi.single j 1 := by
    funext t
    simp [q,Pi.single_apply,Subtype.ext_iff,j]
  simp only [LinearMap.comp_apply,one]
  exact edge j

end GroupOptimization.GeneralDeltaIP.Pair.CellGraph
