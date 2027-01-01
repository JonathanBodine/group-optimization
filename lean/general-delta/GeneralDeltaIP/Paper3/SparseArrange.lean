import GeneralDeltaIP.Paper3.SparseLift

/-!
# Routing the two alternatives through the protected wall
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}

open Grid (Vertex)
open Interior (left right)
open Finset
open BoxGrid (Bridge Tied Distinct)
open Wall (Site Link lo hi kept)
open Tracks (col row Mark owner inside)
open Perimeter (spacing stripWidth usable ratio)
open Subdivision (source target Steps)


def scale (h : ℕ) := 2 * spacing h + 20
def height (h t : ℕ) := (t+1) * (scale h + 1) + scale h + 1
def room (h t : ℕ) := 2 * height h t

theorem scale_bounds (h t : ℕ) : 12 ≤ scale h ∧ 3 ≤ height h t ∧
    2 * spacing h ≤ height h t ∧ scale h ≤ room h t := by
  unfold scale height room
  unfold height scale
  omega

theorem arrange {S : Set (Vertex n)} (size : room h t ≤ n) (cost : S.ncard ≤ t) :
    Nonempty (Tiles n (height h t) (scale h) S) := by
  have few (f : Vertex n → ℕ) :
      ((S.toFinset.image f).card+1)*(scale h+1) < height h t := by
    have small : (S.toFinset.image f).card ≤ t := by
      apply card_image_le.trans
      rwa [Set.toFinset_card,Set.fintypeCard_eq_ncard]
    exact (Nat.mul_le_mul_right _ (show (S.toFinset.image f).card+1 ≤ t+1 by omega)).trans_lt (by unfold height; omega)
  unfold room at size
  obtain ⟨x⟩ := compress n (2*height h t) (scale h)
    (S.toFinset.image (fun v ↦ v.1.val)) (by have := few (fun v ↦ v.1.val); omega) (by omega)
  obtain ⟨y⟩ := compress n (height h t) (scale h)
    (S.toFinset.image (fun v ↦ v.2.val)) (few _) (by omega)
  exact ⟨x,y⟩

theorem mobile {S : Set (Vertex n)} (capacity : h ≤ t) (wide : room h t ≤ L)
    (size : L ≤ n) (sep : separated L S) (inner : ∀ u ∈ S, deep L u) :
    Switch.Mobile left right S h := by
  intro R J _ _ small x g inj sub
  obtain ⟨D⟩ := arrange (S := Set.range x) (wide.trans size) (by
    rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]; omega)
  obtain ⟨pos,rsize,tall,low⟩ := scale_bounds h t
  obtain ⟨fit,_,_,_,side⟩ := Perimeter.thresholds _ _ tall
  let q := D.projectWall rsize
  have ok : ∀ u ∈ Set.range x, ready (scale h) u :=
    fun u hu ↦ deep_ready (inner u (sub hu)) (low.trans wide)
  have fixed := D.fixed rsize (by omega) ok
  have grid := D.model rsize
  have star := Tracks.wallMobile (height h t) h (plain _) (q '' Set.range x) fit
  apply pullMoves grid fixed
  refine star ?_ ?_ small (q ∘ x) g ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    have p := D.inside rsize (by omega) hu (inner _ (sub hu)) (low.trans wide)
    change Tracks.inside (owner _ (D.projectWall _ _)) _
    unfold Tracks.inside scale at *
    omega
  · refine D.apart rsize (by omega) (by unfold scale; omega) (low.trans wide) ok ?_
    exact fun u hu v hv ↦ sep u (sub hu) v (sub hv)
  · intro i j eq
    exact inj (fixed _ (Set.mem_range_self j) _ eq)
  rintro _ ⟨i,rfl⟩
  exact ⟨_,Set.mem_range_self i,rfl⟩

/-- The boundary case is posed directly on the contracted wall. -/
theorem flexible {X Y : Set (Vertex n)} (wide : room h t ≤ L) (size : L ≤ n)
    (capacity : (X ∪ Y).ncard ≤ t) (sep : separated L (X ∪ Y))
    (inner : ∀ u ∈ X, deep L u) (outer : ∀ u ∈ Y, ready (scale h) u)
    (apart : Disjoint X Y) (eq : X.ncard = Y.ncard) (large : ratio k s < Y.ncard) :
    ∃ (r : ℕ) (q : Vertex n → Point r),
      Switch.Model left right (west r) (east r) q ∧ Switch.Fixed q (X ∪ Y) ∧
      Switch.Flexible (west r) (east r) (q '' X) (q '' Y) h k s := by
  obtain ⟨D⟩ := arrange (wide.trans size) capacity
  obtain ⟨pos,rsize,tall,low⟩ := scale_bounds h t
  obtain ⟨_,_,_,width,_⟩ := Perimeter.thresholds _ _ tall
  let q := D.projectWall rsize
  have ok : ∀ u ∈ X ∪ Y, ready (scale h) u := by
    rintro u (hu|hu)
    · exact deep_ready (inner u hu) (low.trans wide)
    exact outer u hu
  have fixed := D.fixed rsize (by omega) ok
  have inj : Set.InjOn q (X ∪ Y) := fun _ _ _ hv e ↦ fixed _ hv _ e
  have cx : (q '' X).ncard = X.ncard := (inj.mono Set.subset_union_left).ncard_image
  have cy : (q '' Y).ncard = Y.ncard := (inj.mono Set.subset_union_right).ncard_image
  refine ⟨height h t,q,D.model rsize,fixed,?_⟩
  apply Perimeter.wallReady _ _ k s (plain _) tall
  · rintro _ ⟨u,hu,rfl⟩
    have mem : u ∈ X ∪ Y := .inl hu
    refine ⟨D.usable rsize pos (by unfold scale; omega) mem (ok u mem),
      owner _ (q u),?_,?_⟩
    · have p := D.inside rsize (by omega) mem (inner _ hu) (low.trans wide)
      change Tracks.inside (owner _ (D.projectWall _ _)) _
      unfold Tracks.inside scale at *
      omega
    unfold Tracks.far Tracks.within Tracks.close
    omega
  · rintro _ ⟨u,hu,rfl⟩
    exact D.usable rsize pos (by unfold scale; omega) (.inr hu) (outer _ hu)
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    have : v = u := fixed _ (.inl hu) _ e
    exact Set.disjoint_left.mp apart hu (this ▸ hv)
  · rw [← Set.image_union]
    exact D.apart rsize (by omega) (by unfold scale; omega) (low.trans wide) ok sep
  · rw [cx,cy,eq]
  rwa [cy]

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
