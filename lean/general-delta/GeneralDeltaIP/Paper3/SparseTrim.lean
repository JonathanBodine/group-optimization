import GeneralDeltaIP.Paper3.SparseTiles

/-!
# Attaching the two omitted wall leaves to their horizontal neighbors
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


namespace Tile

def valid (u : Tile r) :=
  ¬ (u.x = 1 ∧ u.y = 1) ∧ ¬ (u.y = r ∧ u.x = (if r % 2 = 0 then 1 else 2*r))

def toSite (u : Tile r) (ok : u.valid) : Site r :=
  ⟨(⟨u.x,by have := u.hx; omega⟩,⟨u.y,by have := u.hy; omega⟩),u.hx.1,u.hy.1,u.hy.2,ok⟩

def ofSite (v : Site r) : Tile r :=
  ⟨col v,row v,⟨v.property.1,by unfold Tracks.col; omega⟩,
    ⟨v.property.2.1,v.property.2.2.1⟩⟩

theorem ofSite_valid (v : Site r) : (ofSite v).valid := v.property.2.2.2

def change (size : 3 ≤ r) (u : Tile r) : Tile r :=
  ⟨if u.x = 1 then 2 else 2*r-1,u.y,by split <;> omega,u.hy⟩

theorem change_valid (size : 3 ≤ r) (u : Tile r) : (change size u).valid := by
  simp only [valid,change]
  split_ifs <;> omega

def trim (size : 3 ≤ r) (u : Tile r) : Site r :=
  if h : u.valid then u.toSite h else (change size u).toSite (change_valid size u)

theorem trim_ofSite (size : 3 ≤ r) (v : Site r) : trim size (ofSite v) = v := by
  rw [trim,dite_eq_left (ofSite_valid v)]
  rfl

theorem moved (size : 3 ≤ r) (u : Tile r) (bad : ¬u.valid) :
    (u.y = 1 ∨ u.y = r) ∧
    ((u.x = 1 ∧ (change size u).x = 2) ∨ (u.x = 2*r ∧ (change size u).x = 2*r-1)) := by
  unfold valid at bad
  simp only [change]
  split_ifs at * <;> omega

theorem step (size : 3 ≤ r) (u : Tile r) :
    let v := ofSite (trim size u)
    u = v ∨ Adj u v ∨ Adj v u := by
  unfold trim
  by_cases ok : u.valid
  · rw [dite_eq_left ok]
    exact .inl rfl
  rw [dite_eq_right ok]
  change u = change size u ∨ Adj u (change size u) ∨ Adj (change size u) u
  rcases (moved size u ok).2 with ⟨a,b⟩|⟨a,b⟩
  · exact .inr (.inl (.inl ⟨by omega,rfl⟩))
  exact .inr (.inr (.inl ⟨by omega,rfl⟩))

def middle (r m x y : ℕ) := (m+1 ≤ x ∧ x+m ≤ 2*r) ∨ (m+1 ≤ y ∧ y+m ≤ r)

theorem valid_of_middle {u : Tile r} (pos : 2 ≤ m) (h : middle r m u.x u.y) : u.valid := by
  unfold middle at h
  unfold valid
  split_ifs <;> omega

theorem fixed (size : 3 ≤ r) {u v : Tile r} (pos : 2 ≤ m)
    (h : middle r m u.x u.y) (eq : trim size v = trim size u) : v = u := by
  unfold trim at eq
  rw [dite_eq_left (valid_of_middle pos h)] at eq
  by_cases hv : v.valid
  · rw [dite_eq_left hv] at eq
    exact congrArg ofSite eq
  rw [dite_eq_right hv] at eq
  have h' : change size v = u := congrArg ofSite eq
  rw [← h'] at h
  have mv := moved size v hv
  change middle r m (change size v).x v.y at h
  unfold middle at h
  omega

theorem neighbors (e : Link r) : Adj (ofSite (lo r e)) (ofSite (hi r e)) := by
  rcases e with ⟨e|e,ok⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

end Tile

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
