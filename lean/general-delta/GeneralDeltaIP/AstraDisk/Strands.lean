import GeneralDeltaIP.AstraDisk.SideEdges

/-! # Containment in a closed chamber is tested by its edge midpoint -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {i j : Port E} {A : List (Port E)} {z : Plane} {x : F}
    {L : List (Record E F)}
    {S : Set E} {U W C : Set Sphere} {n : ℕ} {t : ℝ}

open _root_.GroupOptimization.GeneralDeltaIP.Astra.Disk.Rings

variable {f : F → Prop} {e : E}

lemma Coded.shade (k : Coded A a b c d f S U W) (e : E) :
    OnePoint.some '' strand (bend A a b) e ⊆ closure U ↔ e ∈ S ∨ f (c e) := by
  by_cases m : e ∈ S
  · apply iff_of_true _ (.inl m)
    rw [k.circle.closure k.sides.region]
    rintro _ ⟨x,l,rfl⟩
    exact .inr ⟨x,mem_iUnion₂.mpr ⟨_,m,l⟩,rfl⟩
  rw [or_iff_right m]
  refine ⟨fun l ↦ (k.mid m).mp ?_,k.edges m⟩
  have s := l (mem_image_of_mem OnePoint.some
    (show lower A e ∈ strand (bend A a b) e from .inl (Arm.right (bend_arm A a b (e,false)).2)))
  rw [k.circle.closure k.sides.region] at s
  exact s.resolve_right (mt (k.drawing.midOn _).mp m)

lemma Coded.fromNode {m} {p : Fin (m+1) → V} {r : Fin (m+1) → E}
    (h : Coded A a b c d f (range r) U W) (row : Carve.Loop a b univ p r)
    (off : owner a b i ∉ range p) (yes : f (c i.1)) :
    (upper A a b (owner a b i) : Sphere) ∈ U := by
  have miss : i.1 ∉ range r := fun m ↦ off (loop_port row (i := i) m)
  have j := (h.mid miss).mpr yes
  exact h.drawing.half (i := i) row h.sides.region off (.inr j) (Arc.left (bend_arm A a b i).2)

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
