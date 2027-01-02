module

public import GroupOptimization.Statements.LinkageWall
import all GroupOptimization.Elementary.Contacts
import all GroupOptimization.EP.MinimalLinkageWall

/-! # Access to both sides of a fence from common contacts

Leave one traversal per column on each side of the middle block.
The contact hulls in the middle carry the fence endpoints. The
reserved traversals connect these endpoints to distinct paths of
the reference linkage on each side.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths LinkageWall FenceClosure Finset
open scoped Classical

/-- Deleting vertices loses at most two reachable targets per deletion. -/
@[expose] public def TransferTwo {U : Type} [DecidableEq U] (D : Digraph U)
    (A B : Finset U) : Prop :=
  ∀ X S : Finset U, S ⊆ A →
    S.card ≤ (B.filter (fun y ↦ ∃ x ∈ S, WalkAvoiding D x y X)).card + 2 * X.card

public theorem fenceContacts (s : ℕ) (hs : 2 ≤ s) :
    ∃ z K : ℕ, 0 < z ∧ 0 < K ∧
      ∀ {U : Type} [Fintype U] [DecidableEq U] {D : Digraph U} {p r : ℕ}
        (P : Linkage D p) (Q : Linkage D r), 1 ≤ p → RelMinimal P Q.arcGraph →
        CommonContacts P Q z (K*p) →
        ∃ (F : AlternatingFence D (2*s) s) (b t : Fin s ↪ Fin r),
          TransferTwo D (univ.image (fun i ↦ (Q.paths (t i)).start)) F.cols.starts ∧
          TransferTwo D F.cols.ends (univ.image (fun i ↦ (Q.paths (b i)).finish)) := by
  obtain ⟨k, w, _, _, hk, hw, fence⟩ := FenceTraversals.explicit.{0} s hs
  obtain ⟨z, K, _, _, hz, hK, pick⟩ :=
    LinkageWall.sizedSelection.{0} k (reserveCount s w) hk (by dsimp [reserveCount]; omega)
  refine ⟨z, K, hz, hK, ?_⟩
  intro U _ _ D p r P Q hp minimal contacts
  obtain ⟨T⟩ := pick P Q hp minimal contacts
  obtain ⟨H, hull, F, _, _, tops, bots⟩ :=
    fence U D T.L _ (middle_ordered (n := s) (w := w) T)
  obtain ⟨be, hb⟩ := choose_indices (ends_inj F.cols) (g := fun i ↦ (H.paths i).finish)
    (fun i ↦ bots (mem_image_of_mem _ (mem_univ i)))
  obtain ⟨te, ht⟩ := choose_indices (starts_inj F.cols) (g := fun i ↦ (H.paths i).start)
    (fun i ↦ tops (mem_image_of_mem _ (mem_univ i)))
  obtain ⟨b, t, bottomPaths, topPaths⟩ := port_access T H hull be te
  refine ⟨F, b, t, ?_, ?_⟩
  · rw [Linkage.starts, funext ht]
    exact topPaths
  · rw [Linkage.ends, funext hb]
    exact bottomPaths

end GroupOptimization.DeltaModularIP.Shared.Flow
