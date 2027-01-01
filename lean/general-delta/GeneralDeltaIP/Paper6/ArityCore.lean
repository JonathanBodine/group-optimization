import GeneralDeltaIP.Paper6.ArityFiber

/-! # Transferring a whole shore to the simple host -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {U : Rows E} {K D I R : Set E} {q : E → E}

/-- The representatives kept on D. -/
def view (R D : Set E) : Set R := Subtype.val ⁻¹' D

theorem view_comp (R D : Set E) : view R Dᶜ = (view R D)ᶜ := rfl

variable [Fintype E]

structure Core (U : Rows E) (K : Set E) (q : E → E) (I R : Set E) : Prop where
  lower : Lower U K q
  anchor : Anchors U K
  pivot : Pivots U q I
  simple : Simplifies (center U I) R

namespace Core

variable (h : Core U K q I R)
include h

theorem determines (w : Whole q D) : Determines (center U I) (view R D) D := by
  intro x hx zero i hi
  rcases h.simple.cover i with dead | ⟨j,hj,eq⟩
  · exact dead _ hx
  have tag := h.lower.local_copy h.anchor h.pivot i j (h.simple.live j hj) eq
  exact (eq x hx).trans (zero ⟨j,hj⟩ (w tag hi))

theorem rank (w : Whole q D) :
    finrank F (project (center U I) D) =
      finrank F (project (project (center U I) R) (view R D)) := by
  let V := center U I
  let pull : (D → F) →ₗ[F] (view R D → F) := Replication.read F
    (fun i : view R D ↦ ⟨i.val.val,i.property⟩)
  have eq : project (project V R) (view R D) = (project V D).map pull := by
    rw [project,project,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  refine le_antisymm (h.determines w).rank ?_
  rw [show center U I = V from rfl,eq]
  exact Submodule.finrank_map_le _ _

theorem order (w : Whole q D) :
    cutOrder (project (center U I) R) (view R D) = cutOrder U D := by
  rw [← (clear_eq _ _ _ _ h.pivot w).2,cutOrder,cutOrder,← view_comp]
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (h.rank w).symm
    (h.rank w.compl).symm) h.simple.rank

theorem enough (w : Whole q D) (incl : K ⊆ D) : 6 ≤ Nat.card (view R D) := by
  choose j kept same using h.lower.visible h.anchor h.pivot h.simple
  let pick : K → view R D := fun i ↦ ⟨⟨j i,kept i⟩,w (same i).symm (incl i.property)⟩
  have inj : Injective pick := by
    intro i k eq
    have e : j i = j k := congrArg (fun z : view R D ↦ z.val.val) eq
    have z : q k = q i := (same k).symm.trans ((congrArg q e.symm).trans (same i))
    exact Subtype.ext (h.lower.anchor (q i) ⟨i.property,rfl⟩ ⟨k.property,z⟩)
  exact h.anchor.large.trans (Nat.card_le_card_of_injective pick inj)

theorem three : ThreeConnected (project (center U I) R) := by
  apply h.lower.three h.anchor h.pivot h.simple
  have u := h.enough (D := Set.univ) (fun _ _ _ _ ↦ Set.mem_univ _) (Set.subset_univ _)
  exact (show 4 ≤ 6 by decide).trans (u.trans
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))

end Core

theorem Lower.core (l : Lower U K q) (a : Anchors U K) :
    ∃ I R, Core U K q I R := by
  obtain ⟨I,p⟩ := pivots_exists U q
  obtain ⟨⟨R,r⟩,_⟩ := simplify_eq U I
  exact ⟨I,R,l,a,p,r⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
