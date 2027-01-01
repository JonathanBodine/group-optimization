import GeneralDeltaIP.AstraDisk.Padding
import GeneralDeltaIP.AstraDisk.Crosscuts

/-! # Alternating boundary pairs cannot be joined by disjoint topological arcs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric
open scoped Classical OnePoint

namespace Village

variable {x y z w : Sphere} {A B C D U W : Set Sphere} {p q : Plane} {r : ℝ}
variable {p : Fin 4 → Sphere}

lemma Four.move (h : Four C p) (m : Sphere ≃ₜ Sphere) : Four (m '' C) (m ∘ p) := by
  obtain ⟨A,B,a,b,eq,k,l,r⟩ := h.pieces
  refine ⟨m.injective.comp h.points,_,_,a.image m.continuous m.injective,
    b.image m.continuous m.injective,?_,?_,mem_image_of_mem _ l,mem_image_of_mem _ r⟩
  · rw [←image_union,eq]
  rw [←image_inter m.injective,k,image_insert_eq,image_singleton]
  rfl

lemma Four.boundary (h : Four C p) (i) : p i ∈ C := by
  obtain ⟨A,B,a,b,eq,k,l,r⟩ := h.pieces
  rw [←eq]
  fin_cases i
  · exact .inl a.left
  · exact .inl l
  · exact .inl a.right
  exact .inr r

lemma Four.proper (h : Four C p) (u : Region Cᶜ U)
    (a : Arc (p 0) (p 2) A) (b : Arc (p 1) (p 3) B)
    (l : A \ {p 0,p 2} ⊆ U) (r : B \ {p 1,p 3} ⊆ U)
    (d : Disjoint A B) : False := by
  obtain ⟨P,Q,g,k,rfl,meet,s,t⟩ := h.pieces
  obtain ⟨X,Y,split,j,z,f,v,_,both⟩ := crosscuts a.ne a g k meet u l
  obtain ⟨con,eq⟩ := b.remove
  have sub : B \ {p 1,p 3} ⊆ U \ A := fun _ m ↦ ⟨r m,fun h ↦ disjoint_left.mp d h m.1⟩
  rcases split.determine con.2 sub with w|w
  · have y : p 3 ∈ closure Y := by rw [z.closure v.1]; exact .inr (.inr t)
    exact disjoint_left.mp d (both.le ⟨closure_mono w (eq.ge b.right),y⟩) b.right
  have x : p 1 ∈ closure X := by rw [j.closure f.1]; exact .inr (.inr s)
  exact disjoint_left.mp d (both.le ⟨x,closure_mono w (eq.ge b.left)⟩) b.left

lemma Four.inside (h : Four equator p)
    (a : Arc (p 0) (p 2) A) (b : Arc (p 1) (p 3) B)
    (s : A ⊆ closure south) (t : B ⊆ closure south)
    (d : Disjoint A B) : False :=
  h.proper hemispheres.region (ribbon_arc a (h.boundary 0) (h.boundary 2) s)
    (ribbon_arc b (h.boundary 1) (h.boundary 3) t)
    (ribbon_inside (h.boundary 0) (h.boundary 2) s) (ribbon_inside (h.boundary 1) (h.boundary 3) t)
    ((padded_off s t d).mono (ribbon_sub a (h.boundary 0) (h.boundary 2))
      (ribbon_sub b (h.boundary 1) (h.boundary 3)))

lemma Four.noCross (h : Four C p) (j : Jordan C) (u : Region Cᶜ U)
    (a : Arc (p 0) (p 2) A) (b : Arc (p 1) (p 3) B)
    (s : A ⊆ closure U) (t : B ⊆ closure U)
    (d : Disjoint A B) : False := by
  obtain ⟨m,e,r⟩ := j.straighten u
  have left := (h.move m)
  rw [e] at left
  refine left.inside (a.image m.continuous m.injective) (b.image m.continuous m.injective)
    ?_ ?_ (disjoint_image_of_injective m.injective d)
  · rw [←r,←m.image_closure]
    exact image_mono s
  rw [←r,←m.image_closure]
  exact image_mono t

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
