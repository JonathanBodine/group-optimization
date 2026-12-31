import GeneralDeltaChallenges.RelationExchange
import GeneralDeltaIP.GroupFresh.Basic
import GeneralDeltaIP.GroupReps.Basic

/-! # Physical coordinates and sums of marked coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x y : Bits (E ⊕ M)}
    {z : Bits M} {d e : E} {a b : M} {i j : I} {F G : Set M}

theorem double_zero (t : ZMod 2) : t + t = 0 := (by decide : ∀ t : ZMod 2, t+t = 0) t

theorem nz_one {t : ZMod 2} (h : t ≠ 0) : t = 1 :=
  (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) t h

theorem sum_zero {u v : ZMod 2} : u + v = 0 ↔ u = v := by
  exact (by decide : ∀ u v : ZMod 2, u + v = 0 ↔ u = v) u v

theorem self_pair (a : M) : pair a a = 0 := funext fun _ ↦ double_zero _

variable [Fintype M]

theorem parity_empty (z : Bits M) : parity ∅ z = 0 := by
  simp [parity]

theorem parity_single (F : Set M) (a : M) (t : ZMod 2) :
    parity F (Pi.single a t) = if a ∈ F then t else 0 := by
  change ∑ b ∈ F.toFinset, Pi.single a t b = _
  by_cases h : a ∈ F
  · rw [ite_eq_left h,sum_eq_single_of_mem a (Set.mem_toFinset.mpr h),Pi.single_eq_same]
    exact fun _ _ ne ↦ Pi.single_eq_of_ne ne _
  rw [ite_eq_right h]
  exact Finset.sum_eq_zero fun b hb ↦ Pi.single_eq_of_ne (fun eq : b = a ↦
    h (eq ▸ (show b ∈ F from Set.mem_toFinset.mp hb))) _

theorem parity_pair (F : Set M) (a b : M) :
    parity F (pair a b) = (if a ∈ F then 1 else 0) + (if b ∈ F then 1 else 0) := by
  rw [pair,map_add,parity_single,parity_single]

theorem parity_pair_zero : parity F (pair a b) = 0 ↔ (a ∈ F ↔ b ∈ F) := by
  rw [parity_pair,sum_zero]
  by_cases ha : a ∈ F <;> by_cases hb : b ∈ F <;> simp [ha,hb]

theorem residual_apply (d : E) (F : Set M) (x : Bits (E ⊕ M)) :
    residual d F x = x (.inl d) + parity F (marks E M x) := rfl

theorem reads_iff : Reads L d F ↔ ∀ x ∈ L, residual d F x = 0 := by
  simp only [Reads,residual_apply,sum_zero]

variable [Fintype I]

theorem Grouped.swap (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (same : g a = g b) : ∃ x, Swaps L a b x := by
  have code : collapse g (pair a b) ∈ C := by
    rw [collapse_pair,same,self_pair]
    exact C.zero_mem
  obtain ⟨x,hx,eq⟩ := grp.lift (by rw [all]; exact Set.subset_univ _) code
  exact ⟨x,hx,eq⟩

theorem Grouped.detects (grp : Grouped T L s r g C) (swap : Swaps L a b x) :
    Detects L d a b ↔ x (.inl d) ≠ 0 := by
  refine ⟨?_,fun n ↦ ⟨x,swap,n⟩⟩
  rintro ⟨y,sy,h⟩
  have eq := grp.inj sy.1 swap.1 (sy.2.trans swap.2.symm)
  rwa [← eq]

theorem Grouped.not_self (grp : Grouped T L s r g C) (a : M) (d : E) :
    ¬ Detects L d a a := by
  rw [grp.detects (show Swaps L a a 0 from ⟨L.zero_mem,by rw [map_zero,self_pair]⟩)]
  simp

end GroupOptimization.GeneralDeltaIP.Relations
