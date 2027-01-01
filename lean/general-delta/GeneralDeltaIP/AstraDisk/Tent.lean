import GeneralDeltaIP.AstraDisk.Lobes

/-! # Spokes from a prescribed boundary point -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

def Rib (x y : Sphere) (U A : Set Sphere) := PTrace A ∧ Arc x y A ∧ A \ {x,y} ⊆ U

structure Tent (X : Set Sphere) (x : Sphere) (U : Set Sphere) (Y : Sphere → Set Sphere) : Prop where
  lines : ∀ y ∈ X, Rib x y U (Y y)
  meet : ∀ y ∈ X, ∀ z ∈ X, y ≠ z → Y y ∩ Y z ⊆ {x}

lemma Rib.mono (h : Rib x y U A) (sub : U ⊆ V) : Rib x y V A :=
  ⟨h.1,h.2.1,h.2.2.trans sub⟩

lemma Rib.other (p : PDomain U) (r : Rib x y U A) (hz : z ∈ frontier U) (m : z ∈ A) :
    z ∈ ({x,y} : Set Sphere) := by_contra fun no ↦ p.2.2.2.1 (r.2.2 ⟨m,no⟩) hz

lemma Rib.apart (p : PDomain U) (r : Rib x y U A) (s : Rib x z U B)
    (hy : y ∈ frontier U) (hz : z ∈ frontier U) (ne : y ≠ z)
    (dis : Disjoint (A \ {x,y}) (B \ {x,z})) : A ∩ B ⊆ {x} := by
  rintro w ⟨ha,hb⟩
  by_contra no
  have wy : w ≠ y := by
    rintro rfl
    exact ne ((s.other p hy hb).resolve_left no)
  have wz : w ≠ z := by
    rintro rfl
    exact ne.symm ((r.other p hz ha).resolve_left no)
  exact Set.disjoint_left.mp dis ⟨ha,not_or.mpr ⟨no,wy⟩⟩ ⟨hb,not_or.mpr ⟨no,wz⟩⟩

lemma Tent.merge (p : PDomain U) (g : Tent A x V Y) (h : Tent B x W F)
    (inc : A ∪ B ⊆ frontier U) (off : Disjoint A B)
    (l : V ⊆ U) (r : W ⊆ U) (dis : Disjoint V W) :
    ∃ Z, Tent (A ∪ B) x U Z ∧ ∀ y ∈ A ∪ B, Z y \ {x,y} ⊆ V ∪ W := by
  let Z := fun y ↦ if y ∈ A then Y y else F y
  have left : ∀ y ∈ A, Z y = Y y := fun _ m ↦ ite_eq_left m
  have right : ∀ y ∈ B, Z y = F y := fun _ m ↦ ite_eq_right (Set.disjoint_right.mp off m)
  have one : ∀ y ∈ A ∪ B, Rib x y U (Z y) ∧ Z y \ {x,y} ⊆ V ∪ W := by
    rintro y (m|m)
    · rw [left _ m]
      exact ⟨(g.lines _ m).mono l,(g.lines _ m).2.2.trans subset_union_left⟩
    rw [right _ m]
    exact ⟨(h.lines _ m).mono r,(h.lines _ m).2.2.trans subset_union_right⟩
  refine ⟨Z,⟨fun _ m ↦ (one _ m).1,?_⟩,fun _ m ↦ (one _ m).2⟩
  intro y hy z hz ne
  have step := Rib.apart p (one _ hy).1 (one _ hz).1 (inc hy) (inc hz) ne
  rcases hy with a|a <;> rcases hz with b|b
  · rw [left _ a,left _ b]; exact g.meet _ a _ b ne
  · apply step
    rw [left _ a,right _ b]
    exact dis.mono (g.lines _ a).2.2 (h.lines _ b).2.2
  · apply step
    rw [right _ a,left _ b]
    exact dis.symm.mono (h.lines _ a).2.2 (g.lines _ b).2.2
  rw [right _ a,right _ b]; exact h.meet _ a _ b ne

lemma Tent.insert (p : PDomain U) (g : Tent X x U Y)
    (inc : insert z X ⊆ frontier U) (fresh : z ∉ X)
    (a : Rib x z U A) (off : ∀ y ∈ X, Disjoint (Y y \ {x,y}) A) :
    ∃ Z, Tent (insert z X) x U Z := by
  let Z := Function.update Y z A
  have eq : Z z = A := Function.update_self ..
  have old : ∀ y ∈ X, Z y = Y y := fun y m ↦
    Function.update_of_ne (show y ≠ z from fun e ↦ fresh (e ▸ m)) _ _
  have apart : ∀ y ∈ X, Z y ∩ Z z ⊆ {x} := by
    intro y m
    rw [old _ m,eq]
    exact Rib.apart p (g.lines _ m) a (inc (.inr m)) (inc (.inl rfl))
      (fun e ↦ fresh (e ▸ m)) ((off _ m).mono_right sdiff_subset)
  refine ⟨Z,?_,?_⟩
  · rintro y (e|m)
    · rw [e,eq]; exact a
    rw [old _ m]; exact g.lines _ m
  rintro y (e|m) w (e'|n) ne
  · exact (ne (e.trans e'.symm)).elim
  · rw [e,inter_comm]
    exact apart _ n
  · rw [e']
    exact apart _ m
  rw [old _ m,old _ n]; exact g.meet _ m _ n ne

end GroupOptimization.GeneralDeltaIP.Astra.Disk
