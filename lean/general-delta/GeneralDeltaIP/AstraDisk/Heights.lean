import GeneralDeltaIP.AstraDisk.Ordered
import GeneralDeltaIP.AstraDisk.Triangle

/-! # Heights for disjoint straight stars with one port on the axis per incidence -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {I J : Type} {k : I → J} {i j : I} {A : List I} {ε : Bool} {z : Plane}

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] lemma point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] lemma point_one (x y : ℝ) : point x y 1 = y := rfl

def dir (ε : Bool) : ℝ := if ε then 1 else -1

def peak (N k : ℕ) : ℝ := ((N : ℝ)+2)^(N-k)

def pivot (N k : ℕ) (ε : Bool) := point k (dir ε * peak N k)
def axis (n : ℕ) := point n 0

lemma peak_pos (N k : ℕ) : 0 < peak N k := by unfold peak; positivity

lemma peak_lt {N x y : ℕ} (h : x < y) (l : y ≤ N) : (N : ℝ) * peak N y < peak N x := by
  have le : N-y+1 ≤ N-x := by omega
  have p : 1 ≤ (N : ℝ)+2 := by linarith
  exact (mul_lt_mul_of_pos_right (by linarith : (N : ℝ) < N+2) (peak_pos N y)).trans_le
    (by rw [mul_comm]; simpa only [peak,pow_succ] using
      (pow_le_pow_right₀ p le))

structure Ports (k : I → J) (A : List I) : Prop where
  complete : ∀ i, i ∈ A
  clear : Clear k A

def left (A : List I) (k : I → J) (v : J) :=
  sInf {n | ∃ i, k i = v ∧ loc A i = n}

lemma left_exists (A : List I) (k : I → J) (i) :
    ∃ j, k j = k i ∧ loc A j = left A k (k i) :=
  Nat.sInf_mem (s := {n | ∃ j, k j = k i ∧ loc A j = n}) ⟨_,i,rfl,rfl⟩

lemma left_le (A : List I) (k : I → J) (i) : left A k (k i) ≤ loc A i :=
  Nat.sInf_le (s := {n | ∃ j, k j = k i ∧ loc A j = n}) ⟨i,rfl,rfl⟩

lemma Ports.left_inj (h : Ports k A) (e : left A k (k i) = left A k (k j)) : k i = k j := by
  obtain ⟨u,p,l⟩ := left_exists A k i
  obtain ⟨v,q,r⟩ := left_exists A k j
  obtain rfl := loc_inj (h.complete u) (l.trans (e.trans r.symm))
  exact p.symm.trans q

lemma Ports.order (h : Ports k A) (l : left A k (k i) < left A k (k j))
    (m : left A k (k j) ≤ loc A i) : loc A j < loc A i := by
  obtain ⟨u,p,a⟩ := left_exists A k i
  obtain ⟨v,q,b⟩ := left_exists A k j
  have ne : k i ≠ k j := fun e ↦ l.ne (congrArg (left A k) e)
  have nv : loc A v ≠ loc A i := fun e ↦
    ne ((congrArg k (loc_inj (h.complete v) e)).symm.trans q)
  have ni : loc A i ≠ loc A j := fun e ↦ ne (congrArg k (loc_inj (h.complete i) e))
  by_contra bad
  have eq := h.clear u (h.complete _) v (h.complete _) i (h.complete _) j (h.complete _)
    (by omega) (by omega) (by omega) p q
  exact ne (p.symm.trans (eq.trans q))

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
