import GeneralDeltaChallenges.Paper6Arity
import GeneralDeltaIP.Paper2.TUPivots
import GeneralDeltaIP.Binary.CutOrder

/-! # Testing anchored cuts in the original binary tableau -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {r n : ℕ} {C : Chart F r n} {e : E ≃ Fin n}
  {p : E → E} {A B D : Set E}

def family (e : E ≃ Fin n) (p : E → E) : Family n :=
  univ.image fun j ↦ univ.filter fun i ↦ p (e.symm i) = e.symm j

theorem complete_family (e : E ≃ Fin n) (p : E → E) (i : E) :
    (univ.filter fun j ↦ p (e.symm j) = i) ∈ family e p :=
  mem_image.mpr ⟨e i,mem_univ _,by rw [e.symm_apply_apply]⟩

theorem whole_test (X : Set (Fin n)) :
    (∀ T ∈ family e p, (T : Set (Fin n)) ⊆ X ∨ (T : Set (Fin n)) ⊆ Xᶜ) ↔
      Whole p (e ⁻¹' X) := by
  constructor
  · intro h i j eq hi
    have a : e i ∈ univ.filter (fun z ↦ p (e.symm z) = p i) := by simp
    have b : e j ∈ univ.filter (fun z ↦ p (e.symm z) = p i) := by simp [eq]
    exact (h _ (complete_family e p (p i))).resolve_right
      (fun neg ↦ (neg a) hi) b
  intro h T ht
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  by_cases hi : ∃ k, p (e.symm k) = e.symm i ∧ k ∈ X
  · obtain ⟨k,kp,kx⟩ := hi
    left
    intro j hj
    simpa using (show e (e.symm j) ∈ X from
      h (i := e.symm k) (j := e.symm j)
        (kp.trans (mem_filter.mp hj).2.symm) (by simp [kx]))
  exact Or.inr fun j hj hjx ↦ hi ⟨j,(mem_filter.mp hj).2,hjx⟩

variable [Fintype E]

theorem host_rank (C : Chart F r n) (e : E ≃ Fin n) :
    finrank F (host C e) = C.table.rank := by
  rw [host,← Matrix.rank_eq_finrank_span_row]
  exact Matrix.rank_reindex (Equiv.refl _) e.symm C.table

theorem host_rank_on (C : Chart F r n) (e : E ≃ Fin n) (X : Set (Fin n)) :
    finrank F (project (host C e) (e ⁻¹' X)) = shoreRank C X := by
  let f : ↥(e ⁻¹' X) ≃ X :=
    ⟨fun i ↦ ⟨e i,i.property⟩,fun j ↦ ⟨e.symm j,by simp [j.property]⟩,
    fun i ↦ Subtype.ext (e.symm_apply_apply i),
    fun j ↦ Subtype.ext (e.apply_symm_apply j)⟩
  let H := C.table.submatrix id (Subtype.val : X → Fin n)
  have eq : project (host C e) (e ⁻¹' X) =
      Submodule.span F (Set.range (H.submatrix id f).row) := by
    rw [project,host, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [eq,← Matrix.rank_eq_finrank_span_row]
  exact Matrix.rank_reindex (Equiv.refl _) f.symm H

theorem host_cut (C : Chart F r n) (e : E ≃ Fin n) (X : Set (Fin n)) :
    cutOrder (host C e) (e ⁻¹' X) =
      shoreRank C X + shoreRank C Xᶜ - C.table.rank := by
  rw [cutOrder,host_rank,host_rank_on,← Set.preimage_compl,host_rank_on]

theorem tests_ok {X : Set (Fin n)} {t : ℕ}
    (h : Feasible C (family e p) t (e '' A) (e '' B) X) :
    A ⊆ e ⁻¹' X ∧ B ⊆ (e ⁻¹' X)ᶜ ∧ Whole p (e ⁻¹' X) ∧
      cutOrder (host C e) (e ⁻¹' X) ≤ t := by
  obtain ⟨a,b,w,small⟩ := h
  exact ⟨fun i hi ↦ a ⟨i,hi,rfl⟩,fun i hi ↦ b ⟨i,hi,rfl⟩,
    (whole_test _).mp w,by rwa [host_cut]⟩

theorem tests_all (a : A ⊆ D) (b : B ⊆ Dᶜ) (w : Whole p D)
    {t : ℕ} (small : cutOrder (host C e) D ≤ t) :
    Feasible C (family e p) t (e '' A) (e '' B) (e '' D) := by
  have eq : e ⁻¹' (e '' D) = D := Set.preimage_image_eq _ e.injective
  refine ⟨Set.image_mono a,?_,(whole_test _).mpr (by rwa [eq]),?_⟩
  · rintro _ ⟨i,hi,rfl⟩ h
    have m : i ∈ e ⁻¹' (e '' D) := h
    rw [eq] at m
    exact b hi m
  rwa [← host_cut C e,eq]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
