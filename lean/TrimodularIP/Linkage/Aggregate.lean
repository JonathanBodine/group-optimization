import TrimodularIP.Linkage.EdgePrism

/-! # A free objective equal to the sum of the listed rows at every lift -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


def unused (D : Matrix ι (Fin n) ℤ) (I J : Finset ι) :=
  univ.filter fun j ↦ ∀ i ∈ J, ∀ x ∈ Lifts D I i, position D j x = 0

def padded (D : Matrix ι (Fin n) ℤ) (I J : Finset ι) (P : Form n) : Form n :=
  P + ∑ j ∈ unused D I J, position D j

theorem padded_lift (hi : i ∈ J) (hx : x ∈ Lifts D I i) : padded D I J P x = P x := by
  rw [padded,LinearMap.add_apply,LinearMap.sum_apply]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro j hj
  exact (mem_filter.mp hj).2 i hi _ hx

theorem recession_level (h : LocalData D F γ I) (hr : PositionRay D r)
    (he : realVec r ∈ kernel D I) (hk : centered F k (realVec r) < 0) :
    centered F k (realVec r) = -1 := by
  obtain ⟨z,hz⟩ := loose_integral h _ he k
  have hb := abs_le.mp (h.rows.loose_le hr k)
  have he' : centered F k (realVec r) = -(z:ℝ) := congrArg Neg.neg hz
  have hl : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith)
  have hu : z ≤ 1 := by exact_mod_cast (show (z:ℝ) ≤ 1 by linarith)
  rw [he',show z = 1 by omega,Int.cast_one]

theorem padded_free (h : LocalData D F γ I)
    (ha : ∀ q, PositionRay D q → realVec q ∈ kernel D I →
      centered F k (realVec q) = -1 → AvoidAll D I J (realVec q)) :
    Free D I (padded D I J (centered F k)) := by
  intro x hx
  obtain ⟨m,q,w,hq,rfl,_⟩ := rays_over h hx
  rw [map_sum]
  apply sum_nonneg
  intro t _
  rw [map_smul,smul_eq_mul]
  apply mul_nonneg (hq t).2.1.le
  have hr := (hq t).1
  have hz := (ray_fiber h hr (empty_subset _)).mpr (subset_empty.mp (hq t).2.2)
  have he : realVec (q t) ∈ kernel D I :=
    mem_kernel.mpr fun i hi ↦ by rw [hz.2 i hi];simp [bit]
  rw [padded,LinearMap.add_apply,LinearMap.sum_apply]
  have hn (i : ι) (_ : i ∈ unused D I J) : 0 ≤ position D i (realVec (q t)) := hr.nonneg i
  rcases le_or_gt 0 (centered F k (realVec (q t))) with hk|hk
  · exact add_nonneg hk (sum_nonneg hn)
  have hk' := recession_level h hr he hk
  obtain ⟨i,hp⟩ := ray_pivot h hr hk'
  have hi : i ∈ unused D I J := mem_filter.mpr ⟨mem_univ _,fun j hj x hx ↦
    ha _ hr he hk' j hj x hx i (ne_zero_of_eq_one hp.1)⟩
  linarith [single_le_sum hn hi,hp.1]

variable [Fintype κ] {h : LocalData D F γ I} {q : Fin n → ℤ}

def names (h : LocalData D F γ I) (J : Finset ι) (d : Fin n → ℝ) :=
  univ.filter fun k ↦ ∃ S, ListEntry h J d S k

def aggregate (h : LocalData D F γ I) (J : Finset ι) (d : Fin n → ℝ) :=
  ∑ k ∈ names h J d, padded D I J (centered F k)

theorem Catalog.free (C : Catalog h J r) : Free D I (aggregate h J (realVec r)) := by
  intro x hx
  rw [aggregate,LinearMap.sum_apply]
  apply sum_nonneg
  intro k hk
  obtain ⟨_,S,L⟩ := mem_filter.mp hk
  exact padded_free h (fun _ ↦ C.avoid L) x hx

end GroupOptimization.TrimodularIP.Linkage
