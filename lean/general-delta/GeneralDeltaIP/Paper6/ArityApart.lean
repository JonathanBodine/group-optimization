import GeneralDeltaIP.Paper6.ArityAlign

/-! # Separating a missing direction by two whole shores -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E J R : Type} {A X : Space E} {S D T : Set E}
  {g : Bits E →ₗ[F] Bits R} {a b : Bits R →ₗ[F] F}
  {q : E → J} {x : Bits E}

theorem split_compl (S : Set E) (x : Bits E) : S.indicator x + Sᶜ.indicator x = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem agree_compl (g : Bits E →ₗ[F] Bits R) (x : Bits E)
    (eq : g (T.indicator x) = g (S.indicator x)) :
    g (Tᶜ.indicator x) = g (Sᶜ.indicator x) := by
  apply add_left_cancel (a := g (T.indicator x))
  rw [← map_add,split_compl,eq,← map_add,split_compl]

theorem whole_inter {D T : Set E} (d : Whole q D) (t : Whole q T) : Whole q (D ∩ T) :=
  fun _ _ eq hi ↦ ⟨d eq hi.1,t eq hi.2⟩

namespace Divide

variable (h : Divide (keep A D) g S a b)
include h

theorem aligned [Fintype J] [Fintype R]
    (inside : LinearMap.ker g ≤ A) (w : Whole q D)
    (thin : ∀ j, width A g (fiber q j) ≤ 1) :
    ∃ T, Whole q T ∧ ∀ x ∈ keep A D, g (T.indicator x) = g (S.indicator x) := by
  let C := {j | Silent (keep A D) g Sᶜ (fiber q j)}
  let T := q ⁻¹' C
  refine ⟨T,fun i j eq hi ↦ (show q j ∈ C from eq ▸ (show q i ∈ C from hi)),?_⟩
  intro x hx
  rw [← sum_pieces q (T.indicator x),← sum_pieces q (S.indicator x),map_sum,map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hit : j ∈ C
  · have sub : q ⁻¹' {j} ⊆ T :=
      fun i hi ↦ (show q i ∈ C from Eq.symm hi ▸ hit)
    rw [masked sub]
    have both : (fiber q j).indicator (S.indicator x) +
        (fiber q j).indicator (Sᶜ.indicator x) = (fiber q j).indicator x := by
      funext i
      by_cases h : i ∈ S <;> by_cases k : i ∈ fiber q j <;> simp [h,k]
    have eq := congrArg g both
    rw [map_add,show g ((fiber q j).indicator (Sᶜ.indicator x)) = 0 from hit x hx,
      add_zero] at eq
    exact eq.symm
  have dis : Disjoint (q ⁻¹' {j}) T :=
    Set.disjoint_left.mpr fun i hi he ↦ hit ((show q i = j from hi) ▸ (show q i ∈ C from he))
  rw [Set.indicator_indicator, Set.disjoint_iff_inter_eq_empty.mp dis,Set.indicator_empty,show (fun _ : E ↦ (0 : F)) = 0 from rfl,map_zero]
  exact ((h.ordered inside w thin j).resolve_right hit x hx).symm

theorem bound [Fintype R] (align : ∀ x ∈ keep A D, g (T.indicator x) = g (S.indicator x)) :
    width A g (D ∩ T) ≤ 1 := by
  refine le_trans (Submodule.finrank_mono
    (show (keep A (D ∩ T)).map g ≤ (keep A D).map g ⊓ LinearMap.ker a from ?_)) h.lp
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,rfl⟩ := Wing.mem_keep_iff.mp hz
  have m := mask_mem D hx
  have eq := align _ m
  rw [Set.indicator_indicator,Set.inter_comm] at eq
  rw [eq]
  exact ⟨⟨_,h.left _ m,rfl⟩,LinearMap.mem_ker.mpr (h.zero _ m)⟩

theorem apart [Fintype J] [Fintype R]
    (inside : LinearMap.ker g ≤ A) (w : Whole q D)
    (thin : ∀ j, width A g (fiber q j) ≤ 1) :
    ∃ T, Whole q T ∧ width A g (D ∩ T) ≤ 1 ∧ width A g (D ∩ Tᶜ) ≤ 1 := by
  obtain ⟨T,wt,al⟩ := h.aligned inside w thin
  exact ⟨T,wt,h.bound al,h.swap.bound (fun x hx ↦ agree_compl g x (al x hx))⟩

end Divide

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
