import GeneralDeltaIP.AstraDisk.ChordClear
import GeneralDeltaIP.AstraDisk.StarPoints

/-! # Gluing two straight-star drawings across the common axis -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {i j : Port E} {A : List (Port E)} {z : Plane} {x : F}
    {L : List (Record E F)}

structure Fold (a b : E → V) (A : List (Port E)) : Prop where
  top : Ports (owner a b) A
  bottom : Ports Prod.fst A

lemma Plan.fold [Fintype E] (g : Plan a b c d)
    (k : Cluster a b c d (active a b) L x) : Fold a b (names L) :=
  ⟨⟨k.complete,k.clear⟩,⟨k.complete,Cluster.edges g k⟩⟩

def upper (A : List (Port E)) (a b : E → V) (v : V) :=
  pivot A.length (left A (owner a b) v) true
def lower (A : List (Port E)) (e : E) := pivot A.length (left A Prod.fst e) false
def bend (A : List (Port E)) (a b : E → V) (i : Port E) :=
  ray A (owner a b) true i ∪ ray A Prod.fst false i

lemma lower_below (A : List (Port E)) (e : E) : lower A e 1 < 0 := by
  simpa [lower,pivot,dir] using peak_pos A.length (left A Prod.fst e)

lemma upper_above (A : List (Port E)) (a b : E → V) (v) : 0 < upper A a b v 1 := by
  simpa [upper,pivot,dir] using peak_pos A.length (left A (owner a b) v)

lemma split_axis (m : z ∈ ray A (owner a b) true i) (n : z ∈ ray A Prod.fst false j) :
    z = axis (loc A i) ∧ z = axis (loc A j) := by
  have l := (ray_bounds m).2.2.1
  have r := (ray_bounds n).2.2.1
  simp [dir] at l r
  have eq := le_antisymm r l
  exact ⟨ray_zero m eq,ray_zero n eq⟩

lemma Fold.unique (h : Fold a b A) (m : z ∈ ray A (owner a b) true i)
    (n : z ∈ ray A Prod.fst false j) : i = j := by
  obtain ⟨l,r⟩ := split_axis m n
  have k := congrArg (fun p : Plane ↦ p 0) (l.symm.trans r)
  exact loc_inj (h.top.complete i) (by simpa [axis] using k)

lemma bend_arm (A : List (Port E)) (a b : E → V) (i : Port E) :
    PolySet (bend A a b i) ∧ Arm (upper A a b (owner a b i)) (lower A i.1) (bend A a b i) := by
  have m : axis (loc A i) ≠ upper A a b (owner a b i) := fun e ↦
    (upper_above A a b (owner a b i)).ne (congrArg (fun x : Plane ↦ x 1) e)
  have n : axis (loc A i) ≠ lower A i.1 := fun e ↦
    (lower_below A i.1).ne' (congrArg (fun x : Plane ↦ x 1) e)
  have poly : PolySet (bend A a b i) := PolySet.union (PTrace.segment _ _) (PTrace.segment _ _)
  refine ⟨poly,?_⟩
  unfold Arm bend
  rw [image_union]
  refine (straightArm m).reverse.concatenate (straightArm n) ?_ ?_
  · rintro _ ⟨z,l,rfl⟩ r
    exact congrArg OnePoint.some (split_axis (a := a) (b := b) (i := i) (j := i) l
      (OnePoint.coe_injective.mem_set_image.mp r)).1
  rw [← image_union]
  exact poly.omit

lemma Fold.meet (h : Fold a b A) (ne : i ≠ j)
    (m : z ∈ bend A a b i) (n : z ∈ bend A a b j) :
    (owner a b i = owner a b j ∧ z = upper A a b (owner a b i)) ∨
    (i.1 = j.1 ∧ z = lower A i.1) := by
  rcases m with m|m <;> rcases n with n|n
  · exact .inl (h.top.meet ne m n)
  · exact (ne (h.unique m n)).elim
  · exact (ne (h.unique n m).symm).elim
  exact .inr (h.bottom.meet ne m n)

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
