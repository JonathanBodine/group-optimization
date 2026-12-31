import GeneralDeltaIP.FacesReturn.Results

/-! # The physical parity equation for one exposed path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Faces

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Rural Angular

variable {E V F I J M : Type} {d m n k h : ℕ}
  {a b : E → V} {H L : Set E} {c d' : E → F} {p : Fin n → V} {q : Fin n → F}

theorem sum_word [Fintype E] (a b : E → V) (H : Set E) (x : Bits V) (z : Bits E) :
    Surface.word a b H x ⬝ᵥ z = ∑ i ∈ H.toFinset, (x (a i) + x (b i)) * z i := by
  unfold dotProduct
  rw [← Finset.sum_subset (Finset.subset_univ H.toFinset)]
  · apply Finset.sum_congr rfl
    intro i hi
    change H.indicator (Clique.cuts a b x) i * _ = _
    rw [Set.indicator_of_mem (Set.mem_toFinset.mp hi)]
    rfl
  intro i _ hi
  change H.indicator (Clique.cuts a b x) i * _ = _
  rw [Set.indicator_of_notMem (mt Set.mem_toFinset.mpr hi),zero_mul]

theorem word_split [Fintype E] {v : Fin (m+2) → V} {e : Fin (m+1) → E}
    (row : Rural.Strip a b H v e) (x : Bits V) (z : Bits E) :
    Surface.word a b H x ⬝ᵥ z = Surface.word a b (shed a b H v) x ⬝ᵥ z +
      ∑ i, (x (v i.castSucc) + x (v i.succ)) * z (e i) := by
  let L := shed a b H v
  have eq : H.toFinset = L.toFinset ∪ univ.image e := by
    ext i
    simp only [Set.mem_toFinset,mem_union,mem_image,mem_univ,true_and]
    exact Set.ext_iff.mp row.cover i
  have dis : Disjoint L.toFinset (univ.image e) := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact Set.disjoint_left.mp (removed row) (Set.mem_toFinset.mp hi) (Set.mem_range_self j)
  rw [sum_word,sum_word,eq,Finset.sum_union dis,Finset.sum_image (row.inj.injOn)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases row.across i with ⟨l,r⟩ | ⟨l,r⟩
  · rw [l,r]
  rw [l,r,add_comm]

end GroupOptimization.GeneralDeltaIP.Faces
