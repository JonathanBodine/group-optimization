import GeneralDeltaChallenges.WingClasses
import GeneralDeltaIP.WingChart.Basic
import GeneralDeltaIP.Binary.CutOrder

/-! # The region of the mixed private rows

Adjoin to the first class all labels touched by a private row
reachable from a mixed row. In the absence of a path to the second
class, the region remains disjoint from that class. Every other
row is constant on the first class and zero elsewhere in the region.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing.Singleton

open Binary Module
open scoped Classical

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D I J : Set ι}
    {P : Chart B D}

def region (P : Chart B D) (I J : Set ι) : Set ι :=
  I ∪ {e | ∃ i ∈ P.slots, Source P I J i ∧ P.row i e = 1}

theorem inside (h : Classes P I J) : region P I J ⊆ D := by
  rintro e (hi | ⟨i,hi,_,one⟩)
  · exact h.left hi
  exact P.supp i hi (show P.row i e ≠ 0 by rw [one]; exact one_ne_zero)

theorem outside (h : Classes P I J) (stop : ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J)
    {e : ι} (he : e ∈ region P I J) : e ∉ J := by
  rcases he with hi | ⟨i,hi,src,one⟩
  · exact Set.disjoint_left.mp h.disjoint hi
  exact fun hj ↦ stop i hi src ⟨e,hj,one⟩

private theorem binary_one {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ h

theorem source_section {i : ι} (hi : i ∈ P.slots) (src : Source P I J i) :
    restrictCoords (ZMod 2) (region P I J) (P.row i) ∈ sectionSpace B (region P I J) := by
  refine mem_sectionSpace.mpr ⟨_,P.mem i hi,?_,rfl⟩
  funext e
  by_contra ne
  exact e.property (Or.inr ⟨i,hi,src,binary_one ne⟩)

theorem other_row (h : Classes P I J)
    (stop : ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J)
    {i : ι} (hi : i ∈ P.slots) (other : ¬ Source P I J i) :
    ∃ a, ∀ e ∈ region P I J, P.row i e = if e ∈ I then a else 0 := by
  obtain ⟨j,hj⟩ := h.first
  refine ⟨P.row i j,?_⟩
  intro e he
  split
  · next mem =>
    exact by_contra fun ne ↦ other ⟨i,hi,⟨e,mem,j,hj,ne⟩,.refl⟩
  next miss =>
    by_contra ne
    have stepD := inside h he
    have missJ := outside h stop he
    obtain ⟨k,hk,⟨s,hs,mix,path⟩,one⟩ := he.resolve_left miss
    exact other ⟨s,hs,mix,path.tail ⟨hk,hi,e,stepD,miss,missJ,one,binary_one ne⟩⟩

end GroupOptimization.GeneralDeltaIP.Wing.Singleton
