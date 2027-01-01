import GeneralDeltaIP.Paper3.SparseModel
import GeneralDeltaIP.PerimeterReady.Results

/-!
# Keeping designated sites and separation after contraction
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


def ready (m : ℕ) (u : Vertex n) :=
  (m ≤ u.1.val ∧ u.1.val+m ≤ n) ∨ (m ≤ u.2.val ∧ u.2.val+m ≤ n)

theorem deep_ready {u : Vertex n} (h : deep L u) (size : m ≤ L) : ready m u :=
  .inl (by unfold deep at h; omega)

namespace Tiles
variable {S : Set (Vertex n)} (D : Tiles n r m S)

theorem marks {u} (hu : u ∈ S) :
    u.1.val ∈ S.toFinset.image (fun p ↦ p.1.val) ∧
    u.2.val ∈ S.toFinset.image (fun p ↦ p.2.val) :=
  ⟨mem_image_of_mem _ (Set.mem_toFinset.mpr hu),mem_image_of_mem _ (Set.mem_toFinset.mpr hu)⟩

theorem middle {u} (hu : u ∈ S) (ok : ready m u) :
    Tile.middle r m (D.tile u).x (D.tile u).y := by
  rcases ok with ⟨a,b⟩|⟨a,b⟩
  · exact .inl (D.x.interior (marks hu).1 a b)
  exact .inr (D.y.interior (marks hu).2 a b)

theorem keep (size : 3 ≤ r) (pos : 2 ≤ m) {u} (hu : u ∈ S) (ok : ready m u) :
    let v := owner (plain r) (D.projectWall size u)
    Tracks.col v = D.x.f u.1.val ∧ Tracks.row v = D.y.f u.2.val := by
  simp only [projectWall,Tile.trim,dite_eq_left (Tile.valid_of_middle pos (D.middle hu ok))]
  exact ⟨rfl,rfl⟩

theorem fixed (size : 3 ≤ r) (pos : 2 ≤ m) (ok : ∀ u ∈ S, ready m u) :
    Switch.Fixed (D.projectWall size) S := by
  intro u hu v eq
  have same : D.tile v = D.tile u := Tile.fixed size pos (D.middle hu (ok u hu)) (Sum.inl.inj eq)
  have coords := (D.tile_iff _ _).mp same
  exact Prod.ext (Fin.ext (D.x.fixed (by omega) (marks hu).1 (by omega) (by omega) coords.1))
    (Fin.ext (D.y.fixed (by omega) (marks hu).2 (by omega) (by omega) coords.2))

theorem inside (size : 3 ≤ r) (pos : 2 ≤ m) {u} (hu : u ∈ S) (hq : deep L u)
    (room : m ≤ L) : Tracks.inside (owner (plain r) (D.projectWall size u)) m := by
  obtain ⟨a,b⟩ := D.keep size pos hu (deep_ready hq room)
  unfold Tracks.inside
  rw [a,b]
  unfold deep at hq
  have := D.x.interior (marks hu).1 (by omega) (by omega)
  have := D.y.interior (marks hu).2 (by omega) (by omega)
  omega

theorem usable (size : 3 ≤ r) (pos : 12 ≤ m) (width : stripWidth h ≤ m)
    {u} (hu : u ∈ S) (ok : ready m u) :
    owner (plain r) (D.projectWall size u) ∈ Perimeter.usable r h := by
  obtain ⟨a,b⟩ := D.keep size (by omega) hu ok
  have mid := D.middle hu ok
  change Tile.middle r m (D.x.f u.1.val) (D.y.f u.2.val) at mid
  unfold Tile.middle at mid
  rintro ⟨v,w⟩
  cases v <;> cases w <;>
    simp only [Perimeter.depth,Perimeter.size,Perimeter.insideOf,
      Perimeter.along,Perimeter.length,a,b,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem apart (size : 3 ≤ r) (pos : 2 ≤ m) (low : s < m) (high : m ≤ L)
    (ok : ∀ u ∈ S, ready m u) (sep : separated L S) :
    Switch.Apart (owner (plain r)) (Tracks.far s) (D.projectWall size '' S) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ small
  obtain ⟨x,y⟩ := D.keep size pos hu (ok u hu)
  obtain ⟨w,z⟩ := D.keep size pos hv (ok v hv)
  unfold Tracks.far Tracks.within Tracks.close at small
  rw [x,y,w,z] at small
  apply congrArg
  by_contra ne
  rcases sep u hu v hv ne with l|l|l|l
  · have := D.x.spread (mem_insert_of_mem (marks hu).1)
      (show u.1.val + m ≤ v.1.val by omega) (by omega)
    omega
  · have := D.x.spread (mem_insert_of_mem (marks hv).1)
      (show v.1.val + m ≤ u.1.val by omega) (by omega)
    omega
  · have := D.y.spread (mem_insert_of_mem (marks hu).2)
      (show u.2.val + m ≤ v.2.val by omega) (by omega)
    omega
  have := D.y.spread (mem_insert_of_mem (marks hv).2)
    (show v.2.val + m ≤ u.2.val by omega) (by omega)
  omega

end Tiles

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
