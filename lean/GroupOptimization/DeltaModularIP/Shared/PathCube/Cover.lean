import GroupOptimization.DeltaModularIP.Shared.PathCube.PathAttach

/-! # Two opposite fibers cover the projection to the two edge blocks -/

namespace GroupOptimization.DeltaModularIP.Shared.PathCube

open Finset
open scoped Classical

variable {r : ℕ} {X : Finset (Bits r)} {A B D : Finset (Fin r)} {p : Bits r}

private theorem cover_keep_twice (sub : B ⊆ D) (x : Bits r) : keep B (keep D x) = keep B x := by
  funext i
  by_cases h : i ∈ B
  · simp [keep,h,sub h]
  simp [keep,h]

private theorem fiber_bound (live : A.Nonempty) (dis : Disjoint A B)
    (face : atFace X A B p) (a : A ⊆ D) (b : B ⊆ D) :
    A.card + 1 ≤ ((X.image (keep D)).filter fun x ↦ keep B x = p).card := by
  apply size
  · obtain ⟨i,hi⟩ := live
    obtain ⟨x,hx,_,_,_,pos⟩ := face i hi
    exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hx,(cover_keep_twice b x).trans pos⟩⟩
  intro i hi
  obtain ⟨x,hx,y,hy,edge,pos⟩ := face i hi
  have same : keep B y = keep B x := by
    funext j
    by_cases h : j ∈ B
    · have ne : j ≠ i := fun e ↦ disjoint_left.mp dis hi (e ▸ h)
      have eq : y j - x j = 0 := by simpa [oneBit,ne] using congrFun edge j
      simp [keep,h,sub_eq_zero.mp eq]
    simp [keep,h]
  refine ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hx,(cover_keep_twice b x).trans pos⟩,
    _,mem_filter.mpr ⟨mem_image_of_mem _ hy,(cover_keep_twice b y).trans (same.trans pos)⟩,?_⟩
  funext j
  by_cases h : j ∈ D
  · simpa only [Pi.sub_apply,keep,ite_eq_left h] using congrFun edge j
  have ne : j ≠ i := fun e ↦ h (e.symm ▸ a hi)
  simp [keep,h,oneBit,ne]

theorem cover :
    open Matrix Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra in
    ∀ {r : ℕ} {S A B : Finset (Fin r)} {X : Finset (Bits r)}, Shape S X →
      A ⊆ S → B ⊆ S → A.Nonempty → B.Nonempty → Disjoint A B → ∀ p q,
      atFace X A B p → atFace X B A q →
      ∀ x ∈ X, keep A x = q ∨ keep B x = p := by
  intro r S A B X h a b ha hb dis p q left right
  let Z := X.image (keep (A ∪ B))
  let L := Z.filter fun x ↦ keep B x = p
  let R := Z.filter fun x ↦ keep A x = q
  have shape : Shape (A ∪ B) Z := project h _ (union_subset a b)
  have lc : A.card + 1 ≤ L.card := fiber_bound ha dis left subset_union_left subset_union_right
  have rc : B.card + 1 ≤ R.card := fiber_bound hb dis.symm right subset_union_right subset_union_left
  have meet : (L ∩ R).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xl,xr⟩ := mem_inter.mp hx
    obtain ⟨yl,yr⟩ := mem_inter.mp hy
    funext i
    by_cases onA : i ∈ A
    · have eq := (mem_filter.mp xr).2.trans (mem_filter.mp yr).2.symm
      simpa [keep,onA] using congrFun eq i
    by_cases onB : i ∈ B
    · have eq := (mem_filter.mp xl).2.trans (mem_filter.mp yl).2.symm
      simpa [keep,onB] using congrFun eq i
    have off : i ∉ A ∪ B := by simp [onA,onB]
    exact (shape.bounds _ (mem_filter.mp xl).1 i off).trans
      (shape.bounds _ (mem_filter.mp yl).1 i off).symm
  have all : L ∪ R = Z := by
    have sub : L ∪ R ⊆ Z := union_subset (filter_subset _ _) (filter_subset _ _)
    apply eq_of_subset_of_card_le sub
    have upper := shape.size
    rw [card_union_of_disjoint dis] at upper
    have := card_union_add_card_inter L R
    omega
  intro x hx
  have mem : keep (A ∪ B) x ∈ L ∪ R := by rw [all]; exact mem_image_of_mem _ hx
  rcases mem_union.mp mem with l | t
  · exact Or.inr ((cover_keep_twice subset_union_right x).symm.trans (mem_filter.mp l).2)
  exact Or.inl ((cover_keep_twice subset_union_left x).symm.trans (mem_filter.mp t).2)

end GroupOptimization.DeltaModularIP.Shared.PathCube
