import TrimodularIP.Linkage.AdjacentB

/-! # Incidence of a prescribed recession ray on a pair fiber -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


theorem Turn.avoids (ht : Turn D I z d) (h : LocalData D F γ I)
    (hi : i ∈ I) (hx : x ∈ Lifts D I i) (hb : Below D x z)
    (hk : centered F k x = 2/3) (hd : centered F k d = -1)
    (hn : 0 ≤ realMat D *ᵥ d) : Avoids D d x := by
  intro j hj
  by_contra hx'
  have he := ht.bit h (lt_of_le_of_ne (hn j) hj.symm)
  have hu := ht.incident h hi hx hb
  have hxj : position D j x = 1 := by
    obtain ⟨r,hr,rfl⟩ := hx
    exact (position_bit h.rows hr.1 j).resolve_left hx'
  have hmin := hu.neg.cancel (j := j) (by simp [hxj,he]) (by simp [he])
  have hh := abs_le.mp ((hmin.bound h.rows).hit k)
  rw [map_add,map_neg] at hh
  linarith

theorem Turn.align (ht : Turn D I x d) (h : LocalData D F γ I)
    (hm : Moves D x (realVec r) d) (hr : PositionRay D r)
    (ha : Avoids D d x) : realVec r = d := by
  have hb : Below D d (realVec r) := by
    intro i hi
    by_contra hd
    exact hd ((hm i (ha _ hd)).2 hi)
  obtain ⟨j,hj,hj'⟩ := ht.active
  have he := (position_bit h.rows hr j).resolve_left (fun hz ↦ one_ne_zero (hj'.symm.trans (hb j hz)))
  have hh := (pivot_ray h.rows hr he).eq hb
  rw [hj',one_smul] at hh
  exact hh.symm

theorem turn_pair_ray (h : LocalData D F γ I) (hn : NoTwo D I)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hp : P = centered F k - centered F l) (hs : Pair D I P i j x y)
    (hx : centered F k x = 2/3) (hx' : centered F l x = -1/3)
    (hy : centered F l y = 2/3) (hy' : centered F k y = -1/3)
    (hr : PositionRay D r) (hk : realVec r ∈ kernel D I)
    (hr₁ : centered F k (realVec r) = -1) (hr₂ : centered F l (realVec r) = -1) :
    Turn D I (x+y) (realVec r) := by
  obtain ⟨d,ht,hm,hd⟩ := hs.corner.turn hk (fun j _ ↦ hr.nonneg j)
    (show centered F k (realVec r) < 0 by linarith)
  have hu := pair_family hi hj hne hs.first.1 hs.second.1
  have hz : 0 ≤ realMat D *ᵥ (x+y) := by
    rw [mulVec_add]
    exact add_nonneg (hs.first.mem h).1 (hs.second.mem h).1
  have he := hm.flat hs.optimal hz ht.kernel hk (fun j _ ↦ hr.nonneg j)
    (by rw [hp,LinearMap.sub_apply,hr₁,hr₂,sub_self])
  have hd' := (ht.ternary h k).resolve_right (by rintro (e|e) <;> linarith)
  have hd'' : centered F l d = -1 := by rw [hp,LinearMap.sub_apply] at he;linarith
  have hdpos : 0 ≤ realMat D *ᵥ d := by
    by_contra hb
    have ht' : Turn D I (∑ t, two x y t) d := by simpa [two,Fintype.sum_bool,add_comm] using ht
    obtain ⟨v,hv⟩ := hu.jump h (pair_small hn i j) ht' hb
    obtain ⟨(_|_),hh⟩ := hv.changed
    · exact hh (hv.fixed h (show centered F l d < 0 by linarith) hx')
    exact hh (hv.fixed h hd hy')
  have ha := ht.avoids h hi hs.first.1 (below_add (hs.first.mem h).1 (hs.second.mem h).1)
    hx hd' hdpos
  have hb := ht.avoids h hj hs.second.1
    (by rw [add_comm];exact below_add (hs.second.mem h).1 (hs.first.mem h).1) hy hd'' hdpos
  have heq := ht.align h hm hr (fun i hi ↦ by rw [map_add,ha _ hi,hb _ hi,zero_add])
  rw [heq]
  exact ht

end GroupOptimization.TrimodularIP.Linkage
