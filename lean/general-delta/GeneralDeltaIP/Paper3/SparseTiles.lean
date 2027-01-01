import GeneralDeltaIP.Paper3.SparseAxis

/-!
# The rectangular quotient, including all horizontal and vertical adjacencies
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


open Relations (Bits)

theorem along {f : ℕ → ℕ} (mono : Monotone f) (g : Fin (n+1) → ZMod 2)
    (steady : ∀ i : Fin n, f i.castSucc = k → f i.succ = k → g i.castSucc = g i.succ)
    (i j : Fin (n+1)) (hi : f i = k) (hj : f j = k) : g i = g j := by
  have ordered (u v : Fin (n+1)) (hu : f u = k) (hv : f v = k) (h : u ≤ v) :
      g u = g v := by
    induction v using Fin.induction with
    | zero =>
      rw [show u = 0 from le_antisymm h (Fin.zero_le u)]
    | succ v ih =>
      rcases h.eq_or_lt with rfl|lt
      · rfl
      have small : u ≤ v.castSucc := by
        rw [Fin.lt_def,Fin.val_succ] at lt
        rw [Fin.le_def,Fin.val_castSucc]
        omega
      have val : f v.castSucc = k :=
        le_antisymm ((mono (by simp)).trans_eq hv) (hu.symm.le.trans (mono small))
      exact (ih val small).trans (steady v val hv)
  rcases le_total i j with h|h
  · exact ordered _ _ hi hj h
  exact (ordered _ _ hj hi h).symm

structure Tile (r : ℕ) where
  x : ℕ
  y : ℕ
  hx : 1 ≤ x ∧ x ≤ 2*r
  hy : 1 ≤ y ∧ y ≤ r

@[ext (iff := false)] theorem Tile.ext {p q : Tile r} (x : p.x = q.x) (y : p.y = q.y) : p = q := by
  cases p; cases q; congr

def Adj (p q : Tile r) :=
  (p.x+1 = q.x ∧ p.y = q.y) ∨ (p.y+1 = q.y ∧ p.x = q.x)

structure Tiles (n r m : ℕ) (S : Set (Vertex n)) where
  x : AxisMap n (2*r) m (S.toFinset.image (fun p ↦ p.1.val))
  y : AxisMap n r m (S.toFinset.image (fun p ↦ p.2.val))

namespace Tiles

variable {S : Set (Vertex n)} (D : Tiles n r m S)

def tile (p : Vertex n) : Tile r :=
  ⟨D.x.f p.1,D.y.f p.2,D.x.bounds _ (by omega),D.y.bounds _ (by omega)⟩

theorem tile_iff (v : Vertex n) (p : Tile r) :
    D.tile v = p ↔ D.x.f v.1 = p.x ∧ D.y.f v.2 = p.y :=
  ⟨fun h ↦ ⟨congrArg Tile.x h,congrArg Tile.y h⟩,fun h ↦ Tile.ext h.1 h.2⟩

theorem onto : Surjective D.tile := by
  intro p
  obtain ⟨i,hi,hx⟩ := D.x.onto _ p.hx.1 p.hx.2
  obtain ⟨j,hj,hy⟩ := D.y.onto _ p.hy.1 p.hy.2
  exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩),Tile.ext hx hy⟩

theorem tied (p : Tile r) :
    Tied (left : Grid.Edge n → Vertex n) right (D.tile ⁻¹' {p}) := by
  intro w steady u hu v hv
  have a := (D.tile_iff u p).mp hu
  have b := (D.tile_iff v p).mp hv
  refine Eq.trans (b := w (v.1,u.2)) ?_ ?_
  · exact along D.x.mono (fun i ↦ w (i,u.2))
      (fun i hx hy ↦ steady (.inl (i,u.2)) (Tile.ext hx a.2) (Tile.ext hy a.2)) _ _ a.1 b.1
  exact along D.y.mono (fun j ↦ w (v.1,j))
    (fun j hx hy ↦ steady (.inr (v.1,j)) (Tile.ext b.1 hx) (Tile.ext b.1 hy)) _ _ a.2 b.2

theorem cross {p q : Tile r} (adj : Adj p q) :
    ∃ e : Grid.Edge n, D.tile (left e) = p ∧ D.tile (right e) = q := by
  rcases adj with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · obtain ⟨i,hi,lo,up⟩ := D.x.cut p.x p.hx.1 (by have := q.hx; omega)
    obtain ⟨j,hj,eq⟩ := D.y.onto _ p.hy.1 p.hy.2
    exact ⟨.inl (⟨i,hi⟩,⟨j,by omega⟩),Tile.ext lo eq,Tile.ext (up.trans hx) (eq.trans hy)⟩
  obtain ⟨j,hj,lo,up⟩ := D.y.cut p.y p.hy.1 (by have := q.hy; omega)
  obtain ⟨i,hi,eq⟩ := D.x.onto _ p.hx.1 p.hx.2
  exact ⟨.inr (⟨i,by omega⟩,⟨j,hj⟩),Tile.ext eq lo,Tile.ext (eq.trans hx) (up.trans hy)⟩

end Tiles

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
