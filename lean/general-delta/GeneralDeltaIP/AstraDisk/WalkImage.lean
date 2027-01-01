import GeneralDeltaIP.AstraDisk.Opposite
import GeneralDeltaIP.AstraDisk.ArcReach
import GeneralDeltaIP.AstraDisk.Projection

/-! # Connected node sets give arcs through only flaps used by two of their nodes -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph Paper.S3
open scoped Classical

namespace Village

variable {E V : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V} {t : E → Set V}
    {C U : Set Sphere} {v : Flap.Node V → Sphere} {J : Flag H t → Set Sphere}
    {X Y : Set V} {i j : Flag H t}

def run (J : Flag H t → Set Sphere) (X : Set V) :=
  ⋃ i ∈ {i : Flag H t | i.val.2 ∈ X ∧ 2 ≤ (i.val.1 ∩ X).ncard}, J i

lemma Net.run_sub (d : Net H t p C U v J) (X : Set V) : run J X ⊆ closure U :=
  iUnion₂_subset fun i _ ↦ d.within i

lemma Net.missed (d : Net H t p C U v J) (X : Set V) : ∃ z, z ∉ run J X := by
  obtain ⟨z,l⟩ := (d.disk.outside d.side).symm.region.1.nonempty
  exact ⟨z,fun m ↦ l (d.run_sub X m)⟩

lemma Net.go [Finite V] (d : Net H t p C U v J) {x y : V} {z : Sphere}
    (m : x ∈ X) (n : y ∈ X) (edge : neighboring H t x y)
    (left : reach (run J X) z (v (.inl x))) : reach (run J X) z (v (.inl y)) := by
  obtain ⟨S,k,b,h,ne⟩ := edge
  have size : 2 ≤ (S ∩ X).ncard := by
    have sub : ({x,y} : Set V) ⊆ S ∩ X :=
      insert_subset ⟨b,m⟩ (singleton_subset_iff.mpr ⟨h,n⟩)
    simpa [ncard_pair ne] using ncard_le_ncard sub
  let i : Flag H t := ⟨(S,x),k,b⟩
  let j : Flag H t := ⟨(S,y),k,h⟩
  have si : J i ⊆ run J X := fun _ l ↦ mem_iUnion₂.mpr ⟨i,⟨m,size⟩,l⟩
  have sj : J j ⊆ run J X := fun _ l ↦ mem_iUnion₂.mpr ⟨j,⟨n,size⟩,l⟩
  have g := extend left si (d.arc i).reverse (d.missed _)
  exact extend g sj (d.arc j) (d.missed _)

lemma Net.path [Finite V] (d : Net H t p C U v J) {x y : V} (k : nodeConnected H t X)
    (m : x ∈ X) (n : y ∈ X) (ne : v (.inl x) ≠ v (.inl y)) :
    ∃ A ⊆ run J X, Arc (v (.inl x)) (v (.inl y)) A := by
  let R (u : V) := reach (run J X) (v (.inl x)) (v (.inl u))
  let f : Bits V := fun u ↦ if R u then 1 else 0
  have step (u) (l : u ∈ X) (w) (r : w ∈ X) (e : neighboring H t u w) : f u = f w := by
    have eq : R u ↔ R w := by
      refine ⟨d.go l r e,d.go r l ?_⟩
      obtain ⟨S,a,b,c,h⟩ := e
      exact ⟨_,a,c,b,h.symm⟩
    simp only [f,eq]
  have g := k f step _ m _ n
  have rx : R x := .inl rfl
  have ry : R y := by by_contra h; simp [f,rx,h] at g
  exact Or.resolve_left ry ne

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
