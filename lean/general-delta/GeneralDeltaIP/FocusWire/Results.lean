import GeneralDeltaIP.FocusWire.Basic
import GeneralDeltaIP.Binary.Duality

/-! # Testing balances at unassigned vertices and at the shared edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark

variable {M V : Type} {G : Ends M V} {H : Set V} {v : V} {i : M}
    {x y : (V ⊕ M) → Bits M} {z : Bits M}

theorem uses_first (i : M) : i ∈ packet G H (first G H i) := Or.inl rfl

theorem uses_last (i : M) : i ∈ packet G H (last G H i) := Or.inr rfl

theorem test_agree [Fintype M] (hx : test G H x = 0) (c : V ⊕ M) :
    Set.EqOn (x c) (values (first G H) x) (packet G H c) := by
  rintro i (rfl|rfl)
  · rfl
  have eq := congrFun hx (Sum.inr i)
  rw [test_edge,Pi.zero_apply,sub_eq_zero] at eq
  exact eq.symm

theorem balanced [Fintype M] [Fintype V] :
    z ∈ dual (tension G) ↔ ∀ v : V, G.diff (Pi.single v 1) ⬝ᵥ z = 0 := by
  constructor
  · exact fun h v ↦ mem_dual.mp h _ ⟨_,rfl⟩
  intro test
  apply mem_dual.mpr
  rintro _ ⟨u,rfl⟩
  have expand : u = ∑ v, u v • (Pi.single v 1 : Bits V) := by
    funext v
    rw [Finset.sum_apply,Fintype.sum_eq_single v]
    · simp
    intro i ne
    rw [Pi.smul_apply,Pi.single_eq_of_ne ne.symm,smul_zero]
  rw [expand,map_sum,sum_dotProduct]
  exact sum_eq_zero fun v _ ↦ by rw [map_smul,smul_dotProduct,test v,smul_zero]

theorem test_accept [Fintype M] [Fintype V] :
    Accept (dual (tension G)) (packet G H) (test G H) := by
  intro x cycles
  constructor
  · intro hx
    refine ⟨values (first G H) x,balanced.mpr ?_,test_agree hx⟩
    intro v
    by_cases hv : v ∈ H
    · have good := balanced.mp (cycles (.inl v)) v
      refine Eq.trans ?_ good
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ packet G H (.inl v)
      · rw [test_agree hx (.inl v) hi]
      have ht : G.tail i ≠ v := by
        intro e
        apply hi
        exact .inl (by simp [first,owner,e,hv])
      have hh : G.head i ≠ v := by
        intro e
        apply hi
        exact .inr (by simp [last,owner,e,hv])
      have zero : G.diff (Pi.single v 1) i = 0 := by
        change (Pi.single v 1 : Bits V) (G.head i) - (Pi.single v 1 : Bits V) (G.tail i) = _
        rw [Pi.single_eq_of_ne ht,Pi.single_eq_of_ne hh,sub_self]
      rw [zero,zero_mul,zero_mul]
    have off := congrFun hx (Sum.inl v)
    rwa [test_vertex,ite_eq_right hv,Pi.zero_apply] at off
  rintro ⟨w,hw,same⟩
  have eq : values (first G H) x = w := funext fun i ↦ same _ (uses_first i)
  funext c
  cases c with
  | inl v => simp [test_vertex,eq,balanced.mp hw v]
  | inr i => rw [test_edge,same _ (uses_first i),same _ (uses_last i),sub_self]; rfl

theorem wireTest : WireTest := fun G H ↦ ⟨use_test G H,test_accept⟩

end GroupOptimization.GeneralDeltaIP.Focus
