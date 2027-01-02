import TrimodularIP.Linkage.Avoid
import TrimodularIP.Sites.Tangent

/-! # Adding a disjoint recession ray to a bounded exposed face

The affine slice is expressed using its translation space V, allowing
additional equations for an arbitrary minimizing face of a fiber.
The split hypothesis only asks for one decomposition at each point. -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {V : Submodule ℝ (Fin n → ℝ)} {e q v : Fin n → ℝ}

def Slice (D : Matrix ι (Fin n) ℤ) (V : Submodule ℝ (Fin n → ℝ)) (x y : Fin n → ℝ) :=
  y - x ∈ V ∧ 0 ≤ realMat D *ᵥ y

def Recedes (D : Matrix ι (Fin n) ℤ) (V : Submodule ℝ (Fin n → ℝ)) (e : Fin n → ℝ) :=
  e ∈ V ∧ 0 ≤ realMat D *ᵥ e

def Avoids (D : Matrix ι (Fin n) ℤ) (e q : Fin n → ℝ) :=
  ∀ i, position D i e ≠ 0 → position D i q = 0

def Below (D : Matrix ι (Fin n) ℤ) (y x : Fin n → ℝ) :=
  ∀ i, position D i x = 0 → position D i y = 0

structure Prism (D : Matrix ι (Fin n) ℤ) (V : Submodule ℝ (Fin n → ℝ))
    (x e : Fin n → ℝ) (c : Form n) (i : ι) : Prop where
  base : 0 ≤ realMat D *ᵥ x
  ray : Recedes D V e
  pivot : Pivot D e i
  split : ∀ y, Slice D V x y → ∃ q v, Slice D V x q ∧ Avoids D e q ∧ Recedes D V v ∧ q + v = y
  opt : ∀ y, Slice D V x y → c x ≤ c y
  strict : ∀ v, Recedes D V v → v ≠ 0 → 0 < c v

omit [Fintype ι] in
theorem Recedes.add (hv : Recedes D V v) (hq : Slice D V x q) :
    Slice D V x (q + v) := by
  refine ⟨?_,by rw [mulVec_add]; exact add_nonneg hq.2 hv.2⟩
  rw [add_sub_right_comm]
  exact V.add_mem hq.1 hv.1

omit [Fintype ι] in
theorem Recedes.scale (hv : Recedes D V v) {t : ℝ} (ht : 0 ≤ t) :
    Recedes D V (t • v) := by
  refine ⟨V.smul_mem _ hv.1,?_⟩
  rw [mulVec_smul]
  exact fun i ↦ mul_nonneg ht (hv.2 i)

namespace Prism
variable (h : Prism D V x e c i)
include h

omit [Fintype ι] in
theorem avoid (hy : Slice D V x y) (he : c y = c x) : Avoids D e y := by
  obtain ⟨q,v,hq,ha,hv,rfl⟩ := h.split _ hy
  have hz : v = 0 := by
    by_contra hn
    rw [map_add] at he
    linarith [h.opt _ hq,h.strict _ hv hn]
  rwa [hz,add_zero]

omit [Fintype ι] in
theorem avoids : Avoids D e x := h.avoid ⟨by simp,h.base⟩ rfl

theorem reverse_step (hy : Slice D V x y) (hb : Below D y (x + e)) :
    ∃ t : ℝ, 0 < t ∧ Slice D V x ((x + e) - t • (y - x)) := by
  have hh : 0 ≤ realMat D *ᵥ (x + e) := by rw [mulVec_add];exact add_nonneg h.base h.ray.2
  obtain ⟨t,ht,hstep⟩ := short Set.finite_univ (fun j ↦ position D j (x + e))
    (fun j ↦ position D j (y - x)) (fun j _ ↦ hh j) (fun j _ hj ↦ by
      rw [map_sub,hb j hj,sub_nonpos]
      exact h.base j)
  refine ⟨t,ht,?_,fun j ↦ ?_⟩
  · rw [sub_right_comm,add_sub_cancel_left]
    exact V.sub_mem h.ray.1 (V.smul_mem _ hy.1)
  change 0 ≤ position D j _
  rw [map_sub,map_smul,sub_nonneg]
  exact hstep _ trivial

theorem remove (hy : Slice D V x y) (hb : Below D y (x + e)) :
    ∃ q, Slice D V x q ∧ c q = c x ∧ ∃ t : ℝ, 0 ≤ t ∧ y = q + t • e := by
  obtain ⟨t,ht,hs⟩ := h.reverse_step hy hb
  obtain ⟨q,v,hq,ha,hv,rfl⟩ := h.split y hy
  obtain ⟨b,w,hb',ha',hw,he⟩ := h.split _ hs
  have hrec : Recedes D V (w + t • v - e) := by
    refine ⟨V.sub_mem (V.add_mem hw.1 (V.smul_mem _ hv.1)) h.ray.1,fun j ↦ ?_⟩
    change 0 ≤ position D j _
    rw [map_sub,map_add,map_smul,smul_eq_mul,sub_nonneg]
    by_cases hj : position D j e = 0
    · rw [hj]
      exact add_nonneg (hw.2 j) (mul_nonneg ht.le (hv.2 j))
    have hh := congrArg (position D j) he
    simp only [map_add,map_sub,map_smul,smul_eq_mul,ha j hj,ha' j hj,h.avoids j hj] at hh
    linarith
  have eq : c b + t * c q + c (w + t • v - e) = c x + t * c x := by
    have hu := congrArg c he
    simp only [map_add,map_sub,map_smul,smul_eq_mul] at hu ⊢
    linarith
  have hzero : w + t • v - e = 0 := by
    by_contra hn
    linarith [h.opt _ hb',mul_le_mul_of_nonneg_left (h.opt _ hq) ht.le,h.strict _ hrec hn]
  rw [hzero,map_zero] at eq
  have hq' : c q = c x := le_antisymm (le_of_mul_le_mul_left (by linarith [h.opt _ hb']) ht)
    (h.opt _ hq)
  refine ⟨q,hq,hq',position D i v,hv.2 i,congrArg (q + ·) (h.pivot.eq ?_)⟩
  intro j hj
  have hj' := congrArg (position D j) hzero
  rw [map_sub,map_add,map_smul,smul_eq_mul,hj,map_zero] at hj'
  have hv' : 0 ≤ position D j v := hv.2 j
  have hw' : 0 ≤ position D j w := hw.2 j
  exact le_antisymm (le_of_mul_le_mul_left (by linarith) ht) hv'

end Prism

end GroupOptimization.TrimodularIP.Linkage
