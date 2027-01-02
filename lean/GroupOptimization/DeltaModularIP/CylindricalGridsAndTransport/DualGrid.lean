import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.Definitions
import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.DualGridHelpers
import GroupOptimization.DeltaModularIP.Shared.SquareTest.Faces

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

section

private theorem dualGrid_aux_perp [Fintype E] (row : I → Bits E) (x : Bits E) :
    x ∈ dual (Submodule.span (ZMod 2) (Set.range row)) ↔ ∀ i, row i ⬝ᵥ x = 0 := by
  constructor
  · exact fun h i ↦ h _ (Submodule.subset_span ⟨i,rfl⟩)
  · intro h
    have sub : Submodule.span (ZMod 2) (Set.range row) ≤
        LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2) x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (dotProduct_comm x _).trans (h i)
    intro y hy
    exact (dotProduct_comm y x).trans (sub hy)

private theorem dualGrid_aux_star (π : F → Set (Rim n)) (v : GridPoint (n+1)) :
    primalRow π v ∘ Sum.inl = Shared.Grid.difference (n+1) (Pi.single v 1) := by
  funext e
  have ne : (grid (n+1)).tail e ≠ (grid (n+1)).head e := by
    rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;> simp [grid, Fin.ext_iff]
  change (if (grid (n+1)).tail e = v ∨ (grid (n+1)).head e = v then 1 else 0) = _
  have entry : Shared.Grid.difference (n+1) (Pi.single v 1) e =
      (Pi.single v 1 : Bits _) ((grid (n+1)).tail e) -
        (Pi.single v 1 : Bits _) ((grid (n+1)).head e) := by cases e <;> rfl
  rw [entry]
  by_cases h : (grid (n+1)).tail e = v
  · have other : (grid (n+1)).head e ≠ v := fun he ↦ ne (h.trans he.symm)
    simp [h, other]
  · by_cases k : (grid (n+1)).head e = v
    · simp [h, k, CharTwo.neg_eq]
    · simp [h, k]

open Shared.Grid.Faces in
private theorem dualGrid_aux_face (F : Type) (p : GridPoint n) :
    faceRow F p ∘ Sum.inl = cycle (n+1) (Pi.single p 1) := by
  have unit (f : Face (n+1) → Shared.Grid.Edge (n+1)) :
      scatter f (Pi.single p 1) = Pi.single (f p) 1 := by
    rw [scatter, LinearMap.sum_apply, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · simp
    · intro q _ ne
      simp [ne]
  funext e
  have b : bottom p ≠ top p := by simp [bottom, top, Fin.ext_iff]
  have l : left p ≠ right p := by simp [left, right, Fin.ext_iff]
  change (if e ∈ ({bottom p, top p, left p, right p} : Set _) then 1 else 0) = _
  simp only [cycle, LinearMap.add_apply, LinearMap.sub_apply, unit, Pi.add_apply, Pi.sub_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff, Pi.single_apply]
  have bl : bottom p ≠ left p := Sum.inl_ne_inr
  have br : bottom p ≠ right p := Sum.inl_ne_inr
  have tl : top p ≠ left p := Sum.inl_ne_inr
  have tr : top p ≠ right p := Sum.inl_ne_inr
  by_cases h : e = bottom p
  · simp [h, b, bl, br]
  by_cases k : e = top p
  · simp [k, b.symm, tl, tr, CharTwo.neg_eq]
  by_cases u : e = left p
  · simp [u, bl.symm, tl.symm, l, CharTwo.neg_eq]
  simp [h, k, u]

private theorem dualGrid_aux_rim [Fintype F] (π : F → Set (Rim n)) (f : F) :
    perimeterRow π f ∈ dual (Submodule.span (ZMod 2) (Set.range (primalRow π))) := by
  apply (dualGrid_aux_perp _ _).mpr
  intro v
  let x := primalRow π v
  have inj : Injective (rimEdge (n := n)) := Shared.SquareTest.rimLabels.1
  have eq : (∑ e : GridEdge (n+1), x (.inl e) * perimeterRow π f (.inl e)) = x (.inr f) := by
    change (∑ e, x (.inl e) * (if e ∈ rimEdge '' π f then 1 else 0)) =
      ∑ i ∈ (π f).toFinset, x (.inl (rimEdge i))
    have filter : Finset.univ.filter (fun e ↦ e ∈ rimEdge '' π f) =
        (π f).toFinset.image rimEdge := by ext; simp
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, filter]
    exact Finset.sum_image inj.injOn
  rw [dotProduct, Fintype.sum_sum_type, eq]
  change x (.inr f) + (∑ j, x (.inr j) * (if j = f then 1 else 0)) = 0
  simp [CharTwo.add_self_eq_zero]

-- Once the identity block is cleared, orthogonality tests only grid gradients.
private theorem dualGrid_aux_clear [Fintype F] (π : F → Set (Rim n))
    (x : Bits (GridEdge (n+1) ⊕ F)) (zero : ∀ j, x (.inr j) = 0) :
    x ∈ dual (Submodule.span (ZMod 2) (Set.range (primalRow π))) ↔
      x ∘ Sum.inl ∈ LinearMap.range (Shared.Grid.Faces.cycle (n+1)) := by
  rw [dualGrid_aux_perp, Shared.Grid.Faces.basis]
  have eq (v : GridPoint (n+1)) : primalRow π v ⬝ᵥ x =
      Shared.Grid.difference (n+1) (Pi.single v 1) ⬝ᵥ (x ∘ Sum.inl) := by
    rw [← dualGrid_aux_star π v, dotProduct, Fintype.sum_sum_type]
    simp [zero, dotProduct]
  constructor
  · intro h y hy
    obtain ⟨a,rfl⟩ := hy
    change Shared.Grid.difference (n+1) a ⬝ᵥ (x ∘ Sum.inl) = 0
    rw [dualGrid_aux_expand a, map_sum, sum_dotProduct]
    exact Finset.sum_eq_zero fun v _ ↦ by rw [map_smul, smul_dotProduct, ← eq, h, smul_zero]
  · intro h v
    rw [eq]
    exact h _ ⟨_,rfl⟩

/-- Lemma 9.6 (Dual grid). On the grid of side n+2, the dual of the extended
incidence row space is spanned by the bounded face rows and the rows (0, π_f, e_f). -/
theorem dualGrid [Fintype F] (π : F → Set (Rim n)) :
    dual (Submodule.span (ZMod 2) (Set.range (primalRow π))) =
      Submodule.span (ZMod 2) (Set.range (faceRow (n := n) F) ∪ Set.range (perimeterRow π)) := by
  let W := Submodule.span (ZMod 2)
    (Set.range (faceRow (n := n) F) ∪ Set.range (perimeterRow π))
  have face (p : GridPoint n) : faceRow F p ∈ W :=
    Submodule.subset_span (.inl ⟨p,rfl⟩)
  have rim (j : F) : perimeterRow π j ∈ W :=
    Submodule.subset_span (.inr ⟨j,rfl⟩)
  apply le_antisymm
  · intro x hx
    let z := ∑ j, x (.inr j) • perimeterRow π j
    have hz : z ∈ W := Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (rim j)
    have perp : z ∈ dual (Submodule.span (ZMod 2) (Set.range (primalRow π))) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (dualGrid_aux_rim π j)
    have zero (j : F) : (x-z) (.inr j) = 0 := by
      simp [z, Finset.sum_apply, perimeterRow]
    obtain ⟨a, ha⟩ := (dualGrid_aux_clear π _ zero).mp (Submodule.sub_mem _ hx perp)
    have rows : x-z = ∑ p, a p • faceRow F p := by
      funext e
      cases e with
      | inl e =>
        change ((x-z) ∘ Sum.inl) e = _
        rw [← ha]
        conv => lhs; rw [dualGrid_aux_expand a, map_sum]
        rw [Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, ← dualGrid_aux_face F p]
        rfl
      | inr j => simp [zero, Finset.sum_apply, faceRow]
    have diff : x-z ∈ W := rows.symm ▸
      (show (∑ p, a p • faceRow F p) ∈ W from
        Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (face p))
    exact sub_add_cancel x z ▸ W.add_mem diff hz
  · apply Submodule.span_le.mpr
    rintro _ (⟨p,rfl⟩ | ⟨j,rfl⟩)
    · exact (dualGrid_aux_clear π _ (fun _ ↦ rfl)).mpr ⟨_, (dualGrid_aux_face F p).symm⟩
    · exact dualGrid_aux_rim π j

end
end GroupOptimization.DeltaModularIP.Disk
end
