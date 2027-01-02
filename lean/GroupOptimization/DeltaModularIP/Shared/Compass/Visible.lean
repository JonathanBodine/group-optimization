import GroupOptimization.DeltaModularIP.Shared.Compass.Read
import GroupOptimization.DeltaModularIP.Shared.Wing.Cost

/-! # Reading a grounded region and lifting interior potentials -/

namespace GroupOptimization.DeltaModularIP.Shared.Compass

open Binary Relations PartialDevice Clique
open scoped Classical

variable {M I J V : Type} {a b : M → V} {X : Set M} {j : J → X}
    {A P D : Set V} {T : Relations.Rel I X}

private theorem project_region (region : Region a b X j A P D)
    (shares : Shares (LinearMap.range (cuts a b)) X T) :
    Replication.copies (reduced T a b D) (atEdge I j) =
      LinearMap.range (cuts (point A a j) (point A b j)) := by
  ext y
  constructor
  · rintro ⟨x,⟨_,u,hu,eq⟩,rfl⟩
    let v : Bits (Option A) := fun p ↦ p.elim 0 fun w ↦ u w
    have same (w : V) (hw : w ∈ A ∪ D) : v (vertex A w) = u w := by
      by_cases ha : w ∈ A
      · simp [v,vertex,ha]
      have hd := (Wing.mem_center_iff.mp hu).2 w (hw.resolve_left ha)
      simp [v,vertex,ha,hd]
    refine ⟨v,?_⟩
    funext k
    change v (vertex A (a (j k))) + v (vertex A (b (j k))) = x (.inr (j k))
    rw [same _ (region.left k),same _ (region.right k)]
    exact congrFun eq (j k)
  rintro ⟨u,rfl⟩
  let v : Bits V := fun w ↦ u (vertex A w) - u none
  have pin : v ∈ Block.center ⊤ D := by
    refine Wing.mem_center_iff.mpr ⟨Submodule.mem_top,fun w hw ↦ ?_⟩
    have away : w ∉ A := fun h ↦ Set.disjoint_left.mp region.separate h hw
    simp [v,vertex,away]
  have hit : restrictCoords (ZMod 2) X (cuts a b v) ∈ T.map (marks I X) := by
    rw [shares.1]
    exact ⟨_,⟨v,rfl⟩,rfl⟩
  obtain ⟨x,hx,eq⟩ := hit
  refine ⟨x,⟨hx,v,pin,eq.symm⟩,?_⟩
  funext k
  refine (congrFun eq (j k)).trans ?_
  change v (a (j k)) + v (b (j k)) = u (vertex A (a (j k))) + u (vertex A (b (j k)))
  unfold v
  rw [sub_add_sub_comm,show u none + u none = 0 from
    (by decide : ∀ x : ZMod 2, x + x = 0) _,sub_zero]

/-- For zero boundary data, every edge carrying a signal has an interior
endpoint, so it belongs to the selected list. -/
private theorem interior (region : Region a b X j A P D)
    (shares : Shares (LinearMap.range (cuts a b)) X T)
    (u : Bits (Option A)) (zero : ∀ w ∈ boundary A P, u w = 0) :
    ∃ x ∈ reduced T a b D, x ∘ atEdge I j = cuts (point A a j) (point A b j) u ∧
      ∀ e ∉ Set.range (atEdge I j), x e = 0 := by
  let v := u ∘ vertex A
  have van (w : V) (hw : w ∉ A \ P) : v w = 0 := by
    apply zero
    by_cases ha : w ∈ A
    · right
      exact ⟨⟨w,ha⟩,show w ∈ P from by_contra fun hp ↦ hw ⟨ha,hp⟩,
        by simp [vertex,ha]⟩
    left
    simp [vertex,ha]
  have pin : v ∈ Block.center ⊤ D := by
    refine Wing.mem_center_iff.mpr ⟨Submodule.mem_top,fun w hw ↦ van w ?_⟩
    exact fun h ↦ Set.disjoint_left.mp region.separate h.1 hw
  have outside (m : M) (miss : ¬ ∃ k, (j k).val = m) : cuts a b v m = 0 := by
    change v (a m) + v (b m) = 0
    rw [van _ (fun h ↦ miss (region.inside m (.inl h))),
      van _ (fun h ↦ miss (region.inside m (.inr h))),zero_add]
  let y := restrictCoords (ZMod 2) X (cuts a b v)
  have eq : embed X y = cuts a b v := by
    funext m
    by_cases hm : m ∈ X
    · exact dite_eq_left hm
    exact (dite_eq_right hm).trans (outside m (by rintro ⟨k,rfl⟩; exact hm (j k).property)).symm
  have mem := (shares.2 y).mpr (show embed X y ∈ LinearMap.range (cuts a b) from ⟨v,eq.symm⟩)
  refine ⟨Sum.elim 0 y,⟨mem,v,pin,rfl⟩,rfl,?_⟩
  rintro (i|m) miss
  · rfl
  apply outside
  rintro ⟨k,hk⟩
  exact miss ⟨k,congrArg Sum.inr (Subtype.ext hk)⟩

theorem regionVisible :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {M I J V : Type} [Fintype M] [Fintype I] [Fintype J] [Fintype V]
      (a b : M → V) (X : Set M) (j : J → X) (A P D : Set V) (T : Relations.Rel I X),
      Region a b X j A P D → Shares (LinearMap.range (cuts a b)) X T →
        Visible (reduced T a b D) (atEdge I j) (point A a j) (point A b j) (boundary A P) := by
  intro M I J V _ _ _ _ a b X j A P D T region shares
  exact ⟨project_region region shares,interior region shares⟩

end GroupOptimization.DeltaModularIP.Shared.Compass
