import GeneralDeltaChallenges.AstraPlanarGrid
import GeneralDeltaIP.FlowScalar.Integrate

/-! # Unit flow on a walk and its boundary values -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset FlowScalar
open scoped Classical
namespace Mesh
variable {p m : ℕ} {x : Arc p m → ℤ}

variable {S : Set Node} {u v : Node}

def Along (p m : ℕ) (S : Set Node) (u v : Node) :=
  ∃ x : Arc p m → ℤ, (∀ e, x e ≠ 0 → tail e ∈ S ∧ head e ∈ S) ∧
    ∀ w, net tail head x w = unit v w - unit u w

private theorem oneArc (e : Arc p m) (ht : tail e ∈ S) (hh : head e ∈ S) :
    Along p m S (tail e) (head e) := by
  refine ⟨fun f ↦ if f = e then 1 else 0,?_,?_⟩
  · intro f hf
    by_cases h : f = e
    · subst f; exact ⟨ht,hh⟩
    · simp [h] at hf
  · intro w
    simp [net,inc]

private theorem Along.symm (h : Along p m S u v) : Along p m S v u := by
  obtain ⟨x,hx,eq⟩ := h
  refine ⟨-x,fun e he ↦ hx e (by simpa using he),fun w ↦ ?_⟩
  simp only [net,Pi.neg_apply,mul_neg,sum_neg_distrib]
  rw [show (∑ e,inc tail head e w * x e) = _ from eq w]
  ring

private theorem Along.trans {w} (h : Along p m S u v) (g : Along p m S v w) :
    Along p m S u w := by
  obtain ⟨x,hx,eq⟩ := h
  obtain ⟨y,hy,eq'⟩ := g
  refine ⟨x+y,?_,fun t ↦ ?_⟩
  · intro e he
    by_cases z : x e = 0
    · exact hy e (by simpa [z] using he)
    · exact hx e z
  · simp only [net,Pi.add_apply,mul_add,sum_add_distrib]
    rw [show (∑ e,inc tail head e t * x e) = _ from eq t,
      show (∑ e,inc tail head e t * y e) = _ from eq' t]
    ring

theorem signedPath (h : Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ Edge p m u v) u v) :
    Along p m S u v := by
  induction h with
  | refl => exact ⟨0,by simp,by simp [net]⟩
  | tail _ h ih =>
    obtain ⟨hu,hv,e,h⟩ := h
    apply ih.trans
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact oneArc e hu hv
    · exact (oneArc e hv hu).symm

def atRim (p : ℕ) (H : Height) (k : ℕ) := H (p-k) (k-p)

theorem atRim_diff {H} (h : Integrates x H) (k) :
    net tail head x (.inl k) = atRim p H k - atRim p H (k+1) := by
  unfold atRim
  by_cases g : k < p
  · rw [net_west x k g,(h.2 _ _).1,show p-1-k+1 = p-k by omega,show p-1-k = p-(k+1) by omega,
      show k-p = 0 by omega,show k+1-p = 0 by omega]
    ring
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp g)
    rw [net_south,(h.2 _ _).2.1,show p-(p+a) = 0 by omega,show p-(p+a+1) = 0 by omega,
      show p+a-p = a by omega,show p+a+1-p = a+1 by omega]

theorem atRim_walk {i j : ℕ} {H} (h : Integrates x H)
    (g : ∀ v, net tail head x v = unit (.inl j) v - unit (.inl i) v) (k) :
    atRim p H k = (if i < k then 1 else 0) - (if j < k then 1 else 0) := by
  induction k with
  | zero => simp [atRim,h.1 p 0 (Or.inl le_rfl)]
  | succ k ih =>
    have eq := (atRim_diff h k).symm.trans (g _)
    simp only [unit,Sum.inl.injEq] at eq
    split_ifs at eq ih ⊢ <;> omega

end Mesh

end GroupOptimization.GeneralDeltaIP.Astra.Planar
