import GeneralDeltaIP.AstraDisk.WalkImage

/-! # A flap with at most three nodes cannot be traversed by both disjoint paths -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations WallGraph Paper.S3
open scoped Classical

namespace Village

variable {E V : Type} {a b : E → V} {H : Set E} {p : Fin 4 → V} {t : E → Set V}
    {C U : Set Sphere} {v : Flap.Node V → Sphere} {J : Flag H t → Set Sphere}
    {X Y : Set V} {i j : Flag H t}

lemma different [Finite V] (small : ∀ A ∈ t '' H, A.ncard ≤ 3) (d : Disjoint X Y)
    (l : 2 ≤ (i.val.1 ∩ X).ncard) (r : 2 ≤ (j.val.1 ∩ Y).ncard) :
    i.val.1 ≠ j.val.1 := by
  intro eq
  rw [←eq] at r
  have v := (ncard_le_ncard (union_subset
    (show i.val.1 ∩ X ⊆ i.val.1 from inter_subset_left)
    (show i.val.1 ∩ Y ⊆ i.val.1 from inter_subset_left))).trans (small _ i.property.1)
  rw [ncard_union_eq (d.mono inter_subset_right inter_subset_right)] at v
  omega

lemma Net.separate [Finite V] (h : Net H t p C U v J) (small : ∀ A ∈ t '' H, A.ncard ≤ 3)
    (d : Disjoint X Y) : Disjoint (run J X) (run J Y) := by
  apply disjoint_left.mpr
  intro z m n
  obtain ⟨i,⟨l,u⟩,m⟩ := mem_iUnion₂.mp m
  obtain ⟨j,⟨r,w⟩,n⟩ := mem_iUnion₂.mp n
  have ne := different (i := i) (j := j) small d u w
  obtain ⟨x,c,rfl⟩ := h.meet i j (by rintro rfl; exact ne rfl) ⟨m,n⟩
  rcases h.vertices _ _ c m with rfl|rfl <;> rcases h.vertices _ _ c n with k|k
  · exact ne (Sum.inr.inj k)
  · contradiction
  · contradiction
  exact disjoint_left.mp d (Sum.inl.inj k ▸ l) r

lemma Net.forbid [Finite V] (h : Net H t p C U v J) (small : ∀ A ∈ t '' H, A.ncard ≤ 3)
    (d : Disjoint X Y) (l : nodeConnected H t X) (r : nodeConnected H t Y)
    (m : p 0 ∈ X) (n : p 2 ∈ X) (u : p 1 ∈ Y) (w : p 3 ∈ Y) : False := by
  obtain ⟨A,a,g⟩ := h.path l m n (h.order.points.ne (by decide : (0 : Fin 4) ≠ 2))
  obtain ⟨B,b,k⟩ := h.path r u w (h.order.points.ne (by decide : (1 : Fin 4) ≠ 3))
  exact h.order.noCross h.disk h.side g k (a.trans (h.run_sub X)) (b.trans (h.run_sub Y))
    ((h.separate small d).mono a b)

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
