import TrimodularIP.Linkage.Aggregate

/-! # Simultaneous minimization of every listed row -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}

variable [Fintype κ] {h : LocalData D F γ I} {q : Fin n → ℤ}

namespace Catalog
variable (C : Catalog h J r)
include C

theorem minimize (L : ListEntry h J (realVec r) S k) (hi : i ∈ J)
    (hx : Best D I (aggregate h J (realVec r)) i x) (hy : y ∈ Lifts D I i) :
    centered F k x ≤ centered F k y := by
  by_contra! hlt
  have hf := hx.mem h
  have hy' : y ∈ fiber D I {i} := by
    obtain ⟨_,hr,rfl⟩ := hy
    exact lift_mem h hr
  have hc : Corner D I x :=
    fun z hz hb ↦ (pivot_lift h (C.sub hi) hx.1).2 _ hb (mem_kernel.mp hz _ (C.sub hi))
  have he : y - x ∈ kernel D I := mem_kernel.mpr fun j hj ↦ by
    rw [mulVec_sub,Pi.sub_apply,hy'.2 _ hj,hf.2 _ hj,sub_self]
  obtain ⟨d,ht,hm,hd⟩ := hc.turn he (fun j hj ↦ by rw [map_sub,hj,sub_zero];exact hy'.1 j)
    (show centered F k (y-x) < 0 by rwa [map_sub,sub_neg])
  have hneg := (ht.ternary h k).resolve_right (by rintro (e|e) <;> linarith)
  have hb : ¬ 0 ≤ realMat D *ᵥ d := by
    intro hb
    obtain ⟨j,hj,hj'⟩ := ht.active
    obtain ⟨q,hq,rfl⟩ := (ht.pivot hj').ray h.rows hb
    have hav := C.avoid L hq ht.kernel hneg _ hi _ hy j (ne_zero_of_eq_one hj')
    exact one_ne_zero (hj'.symm.trans ((hm j hj).2 (by rw [map_sub,hav,hj,sub_zero])))
  obtain ⟨a,hp⟩ := ray_pivot h C.ray L.first
  have hj := ht.ray_joint h (C.sub hi) hf hb ⟨C.zero,C.ray.nonneg⟩ hp
    (fun _ hmem ↦ C.avoids _ ((singleton_subset_iff.mpr hi) hmem))
  have hpad (P : Form n) : padded D I J P d = P d := by
    rw [padded,LinearMap.add_apply,LinearMap.sum_apply]
    apply add_eq_left.mpr
    apply sum_eq_zero
    intro j hj
    have hu := (mem_filter.mp hj).2
    exact (hm j (hu _ hi _ hx.1)).2 (by rw [map_sub,hu _ hi _ hy,hu _ hi _ hx.1,sub_zero])
  have hn (l) (hl : l ∈ names h J (realVec r)) :
      padded D I J (centered F l) d ≤ 0 := by
    obtain ⟨_,T,L'⟩ := mem_filter.mp hl
    have hle := Caps.centeredMinor h.rows hj ![k,l] ![0,1]
    norm_num [Matrix.det_fin_two,L.first,L'.first,hneg] at hle
    rw [hpad]
    linarith [abs_le.mp hle]
  have hh := (hx.optimal h).tangent hf.1 ht.kernel ht.tangent
  rw [aggregate,LinearMap.sum_apply] at hh
  exact (sum_neg' hn ⟨k,mem_filter.mpr ⟨mem_univ _,S,L⟩,by rw [hpad];exact hd⟩).not_ge hh

theorem trace (L : ListEntry h J (realVec r) S k) (hi : i ∈ J)
    (hx : Best D I (aggregate h J (realVec r)) i x) :
    centered F k x = if i ∈ S then 2/3 else -1/3 := by
  split
  · exact universal_apply (L.universal ‹_›) hx.1
  rename_i hn
  exact (lift_value h hx.1 k).resolve_left fun he ↦ L.outside hi hn fun q hq ↦
    (centered_lift h hq k).resolve_right (fun hh ↦ by
      have hle := C.minimize L hi hx ⟨_,hq,rfl⟩
      linarith)

end Catalog

end GroupOptimization.TrimodularIP.Linkage
