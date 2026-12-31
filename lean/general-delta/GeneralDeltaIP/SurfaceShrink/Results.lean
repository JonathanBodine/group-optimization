import GeneralDeltaChallenges.SurfaceShrink
import GeneralDeltaIP.ExteriorGroup.Results

/-! # Suppressing isolated outer contacts -/

namespace GroupOptimization.GeneralDeltaIP.Surface

open Relations WallGraph PairRepair

theorem reduce : Reduce := by
  intro E V _ m n k a b H p y j iso z s t bal x
  obtain ⟨g,spec⟩ := Exterior.groupGaps j
  let w := x ∘ p ∘ j
  let u : Bits V := Function.extend p (w ∘ g) x
  have atP (i) : u (p i) = w (g i) := iso.1.extend_apply (w ∘ g) x i
  have fixed (v) (hv : v ∈ vertices a b H ∪ Set.range y) : u v = x v := by
    by_cases hp : v ∈ Set.range p
    · obtain ⟨i,rfl⟩ := hp
      have keep : i ∈ Set.range j := by_contra fun miss ↦ iso.2 i miss hv
      obtain ⟨l,rfl⟩ := keep
      rw [atP,(spec.1 l).1]
      rfl
    exact Function.extend_apply' _ _ _ hp
  have physical : word a b H u = word a b H x := by
    funext e
    change H.indicator (Clique.cuts a b u) e = H.indicator (Clique.cuts a b x) e
    by_cases he : e ∈ H
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
      change u (a e) + u (b e) = x (a e) + x (b e)
      rw [fixed _ (Or.inl (Or.inl ⟨e,he,rfl⟩)),fixed _ (Or.inl (Or.inr ⟨e,he,rfl⟩))]
    simp [he]
  have inner : u ∘ y = x ∘ y := funext fun i ↦ fixed _ (Or.inr (Set.mem_range_self i))
  have outer : u ∘ p = Replication.read (ZMod 2) g w := funext atP
  have eq := bal u
  rw [physical,inner,outer,dotProduct_comm _ s,Exterior.readTable j g spec w s,
    dotProduct_comm (CyclicTest.readCols j s)] at eq
  exact eq

theorem shrinkOf (extend : Extend) : Shrink := by
  intro E V F _ m n a b H p y c d q r data k j iso
  constructor
  · intro z s t
    constructor
    · intro bal
      obtain ⟨w,big,rfl⟩ := extend a b H p y j z s t bal
      obtain ⟨f,u,v,edge,left,right⟩ := (data.law z w t).mp big
      exact ⟨f,u,v,edge,fun i ↦ left (j i),right⟩
    rintro ⟨f,u,v,edge,left,right⟩
    let w := fun i ↦ f (q i) + u
    have big := (data.law z w t).mpr ⟨f,u,v,edge,fun _ ↦ rfl,right⟩
    have eq : w ∘ j = s := funext left
    rw [← eq]
    exact reduce a b H p y j iso z w t big
  intro x f flat
  obtain ⟨z,edge,rim⟩ := data.localFaces x f flat
  exact ⟨z,edge,fun i ↦ rim (j i)⟩

end GroupOptimization.GeneralDeltaIP.Surface
