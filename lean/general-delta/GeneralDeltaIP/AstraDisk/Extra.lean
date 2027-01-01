import GeneralDeltaIP.AstraDisk.Trim

/-! # One additional edge to be contracted in a drawing -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J K T : E → Set Plane} {W P : Set Plane}
    {x y z d : Plane} {S B : Set E} {U V N : Set Sphere} {s : E → Plane}

def moveEnd (x y z : Plane) : Plane := if z = x then y else z

structure Extra (a b : E → Plane) (J : E → Set Plane) (W P : Set Plane) (x y : Plane) : Prop where
  graph : Drawing a b J W
  poly : PolySet P
  arc : Arm x y P
  vertices : P ∩ W = {x,y}
  joint : ∀ i, P ∩ J i ⊆ W
  fixed : ∀ i, b i ≠ x ∧ b i ≠ y

lemma Extra.ne (g : Extra a b J W P x y) : x ≠ y := Arm.ne g.arc

lemma Extra.left (g : Extra a b J W P x y) : x ∈ W := (g.vertices.ge (.inl rfl)).2

lemma Extra.right (g : Extra a b J W P x y) : y ∈ W := (g.vertices.ge (.inr rfl)).2

lemma Drawing.first (g : Drawing a b J W) (i : E) : a i ∈ W :=
  ((g.vertices i).ge (.inl rfl)).1

lemma Drawing.last (g : Drawing a b J W) (i : E) : b i ∈ W :=
  ((g.vertices i).ge (.inr rfl)).1

lemma Extra.atX (g : Extra a b J W P x y) (i : E) : x ∈ J i ↔ a i = x := by
  constructor
  · intro m
    exact ((g.graph.vertices i).le ⟨g.left,m⟩).resolve_right (g.fixed i).1.symm |>.symm
  intro h
  exact h ▸ Arm.left (g.graph.edge i).2

lemma Extra.atY (g : Extra a b J W P x y) (i : E) : y ∈ J i ↔ a i = y := by
  constructor
  · intro m
    exact ((g.graph.vertices i).le ⟨g.right,m⟩).resolve_right (g.fixed i).2.symm |>.symm
  intro h
  exact h ▸ Arm.left (g.graph.edge i).2

lemma Extra.trimOff (g : Extra a b J W P x y) (i : E) :
    b i ∈ W \ {x} := ⟨g.graph.last i,(g.fixed i).1⟩

lemma moveEnd.image (_hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) :
    moveEnd x y '' W = W \ {x} := by
  ext z
  simp only [mem_image,mem_sdiff,mem_singleton_iff,moveEnd]
  constructor
  · rintro ⟨w,hw,rfl⟩
    split
    · exact ⟨hy,ne.symm⟩
    exact ⟨hw,by assumption⟩
  rintro ⟨hw,n⟩
  exact ⟨z,hw,ite_eq_right n⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
