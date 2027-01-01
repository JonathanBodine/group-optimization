import GeneralDeltaIP.AstraDisk.Heights

/-! # Strict height bounds separate nested stars -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {I J : Type} {k : I → J} {i j : I} {A : List I} {ε : Bool} {z : Plane}

def ray (A : List I) (k : I → J) (ε : Bool) (i : I) :=
  seg (axis (loc A i)) (pivot A.length (left A k (k i)) ε)

lemma ray_layout (m : z ∈ ray A k ε i) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      z = (1-t) • axis (loc A i) + t • pivot A.length (left A k (k i)) ε ∧
      z 0 = (1-t) * loc A i + t * left A k (k i) ∧
      dir ε * z 1 = t * peak A.length (left A k (k i)) := by
  rw [ray,seg,segment_eq_image_lineMap] at m
  obtain ⟨t,h,rfl⟩ := m
  rw [AffineMap.lineMap_apply_module]
  refine ⟨t,h,rfl,?_,?_⟩
  · simp [axis,pivot]
  cases ε <;> simp [dir,axis,pivot]

lemma ray_bounds (m : z ∈ ray A k ε i) :
    left A k (k i) ≤ z 0 ∧ z 0 ≤ loc A i ∧
    0 ≤ dir ε * z 1 ∧ dir ε * z 1 ≤ peak A.length (left A k (k i)) := by
  obtain ⟨t,⟨ht,lt⟩,_,h,g⟩ := ray_layout m
  have l : (left A k (k i) : ℝ) ≤ loc A i := by exact_mod_cast left_le A k i
  rw [h,g]
  exact ⟨by nlinarith,by nlinarith,mul_nonneg ht (peak_pos ..).le,
    mul_le_of_le_one_left (peak_pos ..).le lt⟩

lemma ray_zero (m : z ∈ ray A k ε i) (zero : z 1 = 0) : z = axis (loc A i) := by
  obtain ⟨t,_,eq,_,g⟩ := ray_layout m
  rw [zero,mul_zero] at g
  have e := (mul_eq_zero.mp g.symm).resolve_right (peak_pos ..).ne'
  simpa [e] using eq

lemma Ports.split (h : Ports k A) (l : left A k (k i) < left A k (k j))
    (m : z ∈ ray A k ε i) (n : z ∈ ray A k ε j) : False := by
  have r := ray_bounds m
  have s := ray_bounds n
  have ij := h.order l (by exact_mod_cast s.1.trans r.2.1)
  obtain ⟨t,⟨t₀,_⟩,_,e,g⟩ := ray_layout m
  have p : 1 ≤ t * A.length := by
    have i' : (loc A i : ℝ) < A.length := by exact_mod_cast loc_mem (h.complete i)
    have j' : (loc A j : ℝ)+1 ≤ loc A i := by exact_mod_cast ij
    have m₁ := mul_nonneg t₀ (show 0 ≤ (left A k (k i) : ℝ) from by positivity)
    have m₂ := mul_le_mul_of_nonneg_left i'.le t₀
    linarith [s.2.1]
  have big := peak_lt l ((left_le ..).trans (loc_mem (h.complete j)).le)
  have lt : peak A.length (left A k (k j)) < t * peak A.length (left A k (k i)) := by
    have ht : 0 < t := lt_of_le_of_ne t₀ (by rintro rfl; rw [zero_mul] at p; exact one_pos.not_ge p)
    have w := mul_lt_mul_of_pos_left big ht
    have q := mul_le_mul_of_nonneg_right p (peak_pos A.length (left A k (k j))).le
    rw [one_mul,mul_assoc] at q
    exact q.trans_lt w
  exact lt.not_ge (g.ge.trans s.2.2.2)

lemma Ports.meet (h : Ports k A) (ne : i ≠ j)
    (m : z ∈ ray A k ε i) (n : z ∈ ray A k ε j) :
    k i = k j ∧ z = pivot A.length (left A k (k i)) ε := by
  rcases lt_trichotomy (left A k (k i)) (left A k (k j)) with l|l|l
  · exact (h.split l m n).elim
  case inr.inr => exact (h.split l n m).elim
  refine ⟨h.left_inj l,?_⟩
  obtain ⟨t,_,p,u,r⟩ := ray_layout m
  obtain ⟨s,_,_,v,g⟩ := ray_layout n
  rw [← l] at g v
  obtain rfl : t = s := mul_right_cancel₀ (peak_pos ..).ne' (r.symm.trans g)
  have eq := add_right_cancel (u.symm.trans v)
  have zero : 1-t = 0 := by
    by_contra k
    exact ne (loc_inj (h.complete i) (by exact_mod_cast mul_left_cancel₀ k eq))
  simpa [sub_eq_zero.mp zero |>.symm] using p

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
