import GeneralDeltaIP.Paper3.DiamondArrange

/-!
# Ordered crossings without a planar embedding lemma
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Diamond

open Binary Relations Function
open Module (finrank)
open scoped Classical

variable {n m r k : ℕ} {I : Type}
variable {w : Bits (Tile n)} {u : Bits (Place n)} {A B X K : Set (Place n)} {e : Tile n}
variable {w' : Bits (Tile n)} {u' : Bits (Place n)} {h v : ℕ → ℕ}

theorem Track.step (hh : Track w u h) (vv : Track w' u' v)
    (x : ℕ) (hx : x < 2*n) :
    v (h (x+1)) = v (h x) + 1 ∨ v (h x) = v (h (x+1)) + 1 := by
  rcases hh.speed x hx with inc|dec
  · rw [inc]
    have := hh.valid (x+1) hx
    exact vv.speed _ (by omega)
  rw [dec]
  have := hh.valid x (by omega)
  exact (vv.speed _ (by omega)).symm

/-- x - v(h(x)) is nondecreasing over the whole track. -/
theorem Track.slope (hh : Track w u h) (vv : Track w' u' v)
    {x y : ℕ} (xy : x ≤ y) (last : y ≤ 2*n) :
    v (h y) + x ≤ v (h x) + y := by
  induction y, xy using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih =>
    have := ih (by omega)
    have := hh.step vv y last
    omega

theorem Track.meet (hh : Track w u h) (vv : Track w' u' v) :
    ∃ x ≤ 2*n, v (h x) = x := by
  have ex : ∃ x, x ≤ 2*n ∧ v (h x) ≤ x :=
    ⟨2*n,le_rfl,vv.valid _ (hh.valid _ le_rfl)⟩
  obtain ⟨last,low⟩ := Nat.find_spec ex
  refine ⟨_,last,le_antisymm low ?_⟩
  generalize eq : Nat.find ex = x at last low ⊢
  cases x with
  | zero => omega
  | succ x =>
    have before : x < v (h x) := by
      by_contra! small
      exact Nat.find_min ex (show x < Nat.find ex by omega) ⟨by omega,small⟩
    have := hh.even x (by omega)
    have := vv.even _ (hh.valid x (by omega))
    have := hh.step vv x last
    omega

namespace Lines

variable (H : Lines w u m) (V : Lines w' u' m)
  {i j k : Fin (m+1)} {x y : ℕ}

/-- First intersection in the horizontal coordinate. -/
def start (i j : Fin (m+1)) := Nat.find ((H.path i).meet (V.path j))

theorem spec (i j : Fin (m+1)) : H.start V i j ≤ 2*n ∧
    V.h j (H.h i (H.start V i j)) = H.start V i j :=
  Nat.find_spec ((H.path i).meet (V.path j))

theorem ordered (jk : j < k) (hx : x ≤ 2*n) (_hy : y ≤ 2*n)
    (left : V.h j (H.h i x) = x) (right : V.h k (H.h i y) = y) : x < y := by
  by_contra! yx
  have strict : V.h j (H.h i x) < V.h k (H.h i x) := V.order _ ((H.path i).valid x hx) jk
  have := (H.path i).slope (V.path k) yx hx
  omega

theorem sorted (i : Fin (m+1)) : StrictMono (H.start V i) :=
  fun j k jk ↦ H.ordered V jk (H.spec V i j).1 (H.spec V i k).1 (H.spec V i j).2 (H.spec V i k).2

def Segment (i j : Fin (m+1)) (x : ℕ) : Prop :=
  x ≤ 2*n ∧ H.start V i j ≤ x ∧ ∀ k > j, x < H.start V i k

theorem inside (hx : x ≤ 2*n) (hit : V.h j (H.h i x) = x) : H.Segment V i j x :=
  ⟨hx,Nat.find_min' _ ⟨hx,hit⟩,fun k jk ↦ H.ordered V jk hx (H.spec V i k).1 hit (H.spec V i k).2⟩

theorem base (i j : Fin (m+1)) : H.Segment V i j (H.start V i j) :=
  H.inside V (H.spec V i j).1 (H.spec V i j).2

theorem unique (l : H.Segment V i j x) (r : H.Segment V i k x) : j = k := by
  rcases lt_trichotomy j k with lt|eq|gt
  · exact (not_lt_of_ge r.2.1 (l.2.2 _ lt)).elim
  · exact eq
  exact (not_lt_of_ge l.2.1 (r.2.2 _ gt)).elim

theorem adjacent (i : Fin (m+1)) (j : Fin m) :
    ∃ x, H.Segment V i j.castSucc x ∧ H.Segment V i j.succ (x+1) := by
  have strict := H.sorted V i (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  have := (H.spec V i j.succ).1
  let x := H.start V i j.succ - 1
  have eq : x + 1 = H.start V i j.succ := by omega
  refine ⟨x,⟨by omega,by omega,?_⟩,eq.symm ▸ H.base V i j.succ⟩
  intro l gt
  exact eq.trans_le ((H.sorted V i).monotone (show j.succ ≤ l from gt))

end Lines

end Diamond

end GroupOptimization.GeneralDeltaIP.Paper.S3
