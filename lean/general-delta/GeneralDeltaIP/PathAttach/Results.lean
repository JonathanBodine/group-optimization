import GeneralDeltaChallenges.PathCubeFaces

/-! # Attaching two disjoint trees at one chosen vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathCube

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra
open scoped Classical

variable {r n : ℕ} {X Z : Finset (Fin r → ZMod 2)}
    {A B S : Finset (Fin r)} {x y u v : Fin r → ZMod 2}

@[simp] theorem keep_zero (S : Finset (Fin r)) : keep S 0 = 0 := by
  funext i
  simp [keep]

@[simp] theorem keep_univ (x : Bits r) : keep univ x = x := by
  funext i
  simp [keep]

theorem keep_congr {A : Finset (Fin r)} : keep A x = keep A y ↔ ∀ j ∈ A, x j = y j := by
  constructor
  · intro h i hi
    simpa [keep,hi] using congrFun h i
  intro h
  funext j
  by_cases hj : j ∈ A
  · simp [keep,hj,h j hj]
  simp [keep,hj]

theorem keep_sub (A : Finset (Fin r)) (x y : Bits r) :
    keep A (x - y) = keep A x - keep A y := by
  funext j
  by_cases hj : j ∈ A <;> simp [keep,hj]

theorem keep_add (A : Finset (Fin r)) (x y : Bits r) :
    keep A (x + y) = keep A x + keep A y := by
  funext j
  by_cases hj : j ∈ A <;> simp [keep,hj]

theorem keep_self (h : supported A x) : keep A x = x := by
  funext i
  by_cases hi : i ∈ A
  · simp [keep,hi]
  simp [keep,hi,h i hi]

theorem keep_disjoint (d : Disjoint A B) (h : supported B x) : keep A x = 0 := by
  rw [← keep_zero A,keep_congr]
  exact fun i hi ↦ h i (disjoint_left.mp d hi)

theorem keep_twice (h : A ⊆ B) (x : Bits r) : keep A (keep B x) = keep A x :=
  keep_congr.mpr fun i hi ↦ by simp [keep,h hi]

theorem link_project (h : link X x) (B : Finset (Fin r)) :
    link (projects X B) (keep B x) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  exact ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,(keep_sub ..).symm⟩

theorem link_zero (h : X.Nonempty) : link X 0 := by
  obtain ⟨a,ha⟩ := h
  exact ⟨_,ha,_,ha,sub_self _⟩

theorem link_symm (h : link X x) : link X (-x) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  exact ⟨_,hv,_,hu,(neg_sub ..).symm⟩

theorem minus (x : Bits r) : -x = x := by
  funext i
  exact (show ∀ t : ZMod 2, -t = t from by decide) (x i)

theorem attach_ok : Attach := by
  intro r A B X Z left right dis u hu
  have same (z) (h : link X z ∨ link Z z) : link (PathCube.attach X Z u) z := by
    rcases h with ⟨x,hx,y,hy,rfl⟩ | ⟨x,hx,y,hy,rfl⟩
    · exact ⟨_,mem_union_left _ hx,_,mem_union_left _ hy,rfl⟩
    exact ⟨_,mem_union_right _ (mem_image_of_mem _ hx),_,
      mem_union_right _ (mem_image_of_mem _ hy),by abel⟩
  refine ⟨⟨mem_union_left _ left.root,?_,?_,?_⟩,same⟩
  · intro x hx i hi
    rw [mem_union,not_or] at hi
    rcases mem_union.mp hx with hx|hx
    · exact left.bounds _ hx i hi.1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    simp only [Pi.add_apply,right.bounds _ hv i hi.2,left.bounds _ hu i hi.1,add_zero]
  · intro i hi
    exact same _ ((mem_union.mp hi).imp (left.steps _) (right.steps _))
  let Y := Z.image (fun v ↦ v + u)
  have both : u ∈ X ∩ Y := mem_inter.mpr ⟨hu,mem_image.mpr ⟨0,right.root,zero_add _⟩⟩
  have lower := card_pos.mpr (show (X ∩ Y).Nonempty from ⟨u,both⟩)
  have := card_union_add_card_inter X Y
  have := left.size
  have := right.size
  have upper : Y.card ≤ Z.card := card_image_le
  rw [card_union_of_disjoint dis]
  change (X ∪ Y).card ≤ _
  omega

end GroupOptimization.GeneralDeltaIP.PathCube
