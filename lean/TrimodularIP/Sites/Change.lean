import TrimodularIP.Sites.ResidueGrid

/-! # Changing origin while preserving all physical slacks

The two signed row lists are compared as sets of affine functions.
They may include arbitrary duplicate rows.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

theorem slack_bag {α : Type} [Fintype α] (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (f : α → Index ι κ) {b : α → ℤ} (hb : 0 ≤ b) :
    ∃ t : Index ι κ → ℤ, 0 ≤ t ∧
      ∀ x, slack D F t x = ∑ a, realVec b a * slack D F (atom (f a)) x := by
  let t : Index ι κ → ℤ := ∑ a, b a • atom (f a)
  have ht (i) : t i = ∑ a, if i = f a then b a else 0 := by
    simp [t,atom,Pi.single_apply]
  refine ⟨t,fun i ↦ ?_,fun x ↦ ?_⟩
  · rw [ht]
    exact sum_nonneg fun a _ ↦ by split; exact hb a; exact le_rfl
  rw [slack_sum]
  simp only [realVec_apply,ht,Int.cast_sum,apply_ite Int.cast,Int.cast_zero,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ by simp

structure Change (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (D' : Matrix ι' (Fin n) ℤ) (F' : Matrix κ' (Fin n) ℝ) (v : Fin n → ℝ) where
  L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)
  forward : ∀ a', ∃ a, ∀ x, slack D' F' (atom a') x = slack D F (atom a) (v + L x)
  backward : ∀ a, ∃ a', ∀ x, slack D F (atom a) (v + L x) = slack D' F' (atom a') x

namespace Change

variable (c : Change D F D' F' v)

def point (x : Fin n → ℝ) := v + c.L x

@[simp] theorem origin : c.point 0 = v := by simp [point]

theorem onto (x : Fin n → ℝ) : ∃ y, c.point y = x :=
  ⟨c.L.symm (x-v),by simp [point]⟩

include c

theorem box (x : Fin n → ℝ) : InQ3 D' F' x ↔ InQ3 D F (c.point x) := by
  rw [slab_atoms,slab_atoms]
  constructor
  · intro hx a
    obtain ⟨b,hb⟩ := c.backward a
    rw [point,hb]
    exact hx b
  intro hx a
  obtain ⟨b,hb⟩ := c.forward a
  rw [hb]
  exact hx b

theorem grid (m : ℤ) (x : Fin n → ℝ) : Grid D' F' m x ↔ Grid D F m (c.point x) := by
  constructor
  · intro hx a
    obtain ⟨b,hb⟩ := c.backward a
    rw [point,hb]
    exact hx b
  intro hx a
  obtain ⟨b,hb⟩ := c.forward a
  rw [hb]
  exact hx b

theorem transfer (hm : MassRows D F γ) (hm' : MassRows D' F' γ') (x : Fin n → ℝ) :
    (∃ r, realVec r = x ∧ TargetResidue γ' r) ↔
    ∃ r, realVec r = c.point x ∧ TargetResidue γ r := by
  rw [← physical_lattice hm,← physical_lattice hm',c.grid]

theorem exclusion (hm : MassRows D F γ) (hm' : MassRows D' F' γ') (hex : Excludes D F γ) :
    Excludes D' F' γ' := by
  intro r hr ht
  obtain ⟨w,hw,hw'⟩ := (c.transfer hm hm' _).mp ⟨r,rfl,ht⟩
  exact hex w (by rw [hw]; exact (c.box _).mp hr) hw'

theorem vertex (hx : Vertex D' F' x) : Vertex D F (c.point x) := by
  refine ⟨(c.box _).mp hx.1,fun d hd hd' ↦ ?_⟩
  obtain ⟨b,rfl⟩ := c.L.surjective d
  have he := hx.2 b ((c.box _).mpr (by simpa [point,add_assoc] using hd))
    ((c.box _).mpr (by simpa [point,add_sub_assoc] using hd'))
  rw [he,map_zero]

theorem push {b : Index ι' κ' → ℤ} (hb : 0 ≤ b) :
    ∃ t : Index ι κ → ℤ, 0 ≤ t ∧ ∀ x, slack D F t (c.point x) = slack D' F' b x := by
  choose f hf using c.forward
  obtain ⟨t,ht,he⟩ := slack_bag D F f hb
  refine ⟨t,ht,fun x ↦ ?_⟩
  rw [he,slack_sum D' F' b]
  simp only [hf,point]

theorem pull (hq : 0 ≤ q) :
    ∃ t : Index ι' κ' → ℤ, 0 ≤ t ∧ ∀ x, slack D' F' t x = slack D F q (c.point x) := by
  choose f hf using c.backward
  obtain ⟨t,ht,he⟩ := slack_bag D' F' f hq
  refine ⟨t,ht,fun x ↦ ?_⟩
  rw [he,slack_sum D F q]
  simp only [point,hf]

theorem candidate (hm : MassRows D F γ) (hm' : MassRows D' F' γ') (hex : Excludes D F γ)
    {b : Index ι' κ' → ℤ} (hb : Candidate D' F' γ' x b) :
    ∃ t, Candidate D F γ (c.point x) t ∧ ∀ y, slack D F t (c.point y) = slack D' F' b y := by
  obtain ⟨t,ht,he⟩ := c.push hb.nonneg
  have hv := c.vertex hb.vertex
  have hc := grid_three hm hex hv ((c.grid 3 x).mp (chart_grid hb.chart))
  refine ⟨t,⟨hv,hc,ht,(he _).trans hb.tight,fun r hr ↦ ?_⟩,he⟩
  obtain ⟨y,hy⟩ := c.onto (realVec r)
  obtain ⟨z,rfl,hz⟩ := (c.transfer hm hm' y).mpr ⟨r,hy.symm,hr⟩
  rw [← hy,he]
  exact hb.target z hz

end Change

end Projection
end GroupOptimization.TrimodularIP.Sites
