import GeneralDeltaIP.TrackNetMenger.Results
import GeneralDeltaChallenges.PruneGrid

/-!
# A rotated checkerboard with directed diagonals
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}

/-- Each cell has four edges between corners and its center. We use the
two diagonal axes to obtain eastbound and northbound paths, whose mutual
intersections need no planar uncrossing theorem. -/
abbrev Place (n : ℕ) := Fin (2*n+1) × Fin (2*n+1)
abbrev Tile (n : ℕ) := (Fin n × Bool) × (Fin n × Bool)

def place (n x y : ℕ) : Place n := (⟨min x (2*n),by omega⟩,⟨min y (2*n),by omega⟩)

theorem place_fst {x y : ℕ} (h : x ≤ 2*n) : (place n x y).1.val = x := min_eq_left h
theorem place_snd {x y : ℕ} (h : y ≤ 2*n) : (place n x y).2.val = y := min_eq_left h

theorem place_eta (p : Place n) : place n p.1.val p.2.val = p :=
  Prod.ext (Fin.ext (place_fst (by omega))) (Fin.ext (place_snd (by omega)))

def edgeCoord (i : Fin n × Bool) : Fin (2*n+1) := ⟨2*i.1.val + (if i.2 then 2 else 0),by
  split <;> omega⟩
def midCoord (i : Fin n × Bool) : Fin (2*n+1) := ⟨2*i.1.val+1,by omega⟩

def corner (e : Tile n) : Place n := (edgeCoord e.1,edgeCoord e.2)
def middle (e : Tile n) : Place n := (midCoord e.1,midCoord e.2)
def entry (e : Tile n) := if e.1.2 then middle e else corner e
def exit (e : Tile n) := if e.1.2 then corner e else middle e

theorem slope (e : Tile n) :
    (exit e).1.val = (entry e).1.val + 1 ∧
    ((exit e).2.val = (entry e).2.val + 1 ∨ (entry e).2.val = (exit e).2.val + 1) ∧
    ((entry e).1.val + (entry e).2.val) % 2 = 0 := by
  rcases e with ⟨⟨i,_|_⟩,⟨j,_|_⟩⟩ <;> simp [entry,exit,corner,middle,edgeCoord,midCoord] <;> omega

theorem start_inj : Injective (fun e : Tile n ↦ (entry e,e.1.2,e.2.2)) := by
  rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ ⟨⟨i',a'⟩,⟨j',b'⟩⟩ eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨eq,rfl,rfl⟩ := eq
  have x := congrArg (fun p ↦ p.1.val) eq
  have y := congrArg (fun p ↦ p.2.val) eq
  cases a <;> simp [entry,corner,middle,edgeCoord,midCoord] at x y ⊢ <;> omega

def fitted (w : Bits (Tile n)) (u : Bits (Place n)) (e : Tile n) : Prop :=
  u (entry e) + u (exit e) = w e

theorem fitted_iff (w : Bits (Tile n)) (u : Bits (Place n)) (e : Tile n) :
    fitted w u e ↔ u (corner e) + u (middle e) = w e := by
  simp only [fitted,entry,exit]
  split <;> simp [add_comm]

def score (w : Bits (Tile n)) (u : Bits (Place n)) : ℤ :=
  ∑ e, if fitted w u e then 1 else 0

theorem score_bounds (w : Bits (Tile n)) (u : Bits (Place n)) :
    0 ≤ score w u ∧ score w u ≤ 4*(n:ℤ)^2 := by
  constructor
  · apply Finset.sum_nonneg
    intro e _
    split <;> simp
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ (1:ℤ)) (fun i _ ↦ ?_)) ?_
  · split <;> simp
  simp [Tile]
  nlinarith

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
