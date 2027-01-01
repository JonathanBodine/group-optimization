module

public import GroupOptimization.Elementary.Unrooted
import all GroupOptimization.Elementary.Bramble

/-! # Height accounting for the directed grid threshold.
Keep the actual witness in the estimates from Paper II, Elementary.*.
Their tower has base n+2. One final exponentiation absorbs the offset.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Elementary LinkageWall BrambleWall
open scoped Classical

variable {α : Type*} {s f g : α → ℕ}

/-- A concrete height together with the estimate at every parameter. -/
structure Sized (s f : α → ℕ) where
  height : ℕ
  bound : ∀ i, f i ≤ tower height (s i)

namespace Sized

def base : Sized s s := ⟨0, fun _ ↦ Nat.le_add_right ..⟩

def const (d : ℕ) : Sized s (fun _ ↦ d) := by
  refine ⟨d, fun i ↦ ?_⟩
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih => exact Nat.lt_of_le_of_lt ih (tower_step d _)

def mono {g : α → ℕ} (h : Sized s f) (he : ∀ i, g i ≤ f i) : Sized s g :=
  ⟨h.height,fun i ↦ (he i).trans (h.bound i)⟩

def max (hf : Sized s f) (hg : Sized s g) : Sized s (fun i ↦ Max.max (f i) (g i)) := by
  let p := hf.height
  let q := hg.height
  have hp := hf.bound
  have hq := hg.bound
  exact ⟨Max.max p q, fun i ↦ max_le ((hp i).trans (tower_height (le_max_left ..) _))
    ((hq i).trans (tower_height (le_max_right ..) _))⟩

def add (hf : Sized s f) (hg : Sized s g) : Sized s (fun i ↦ f i + g i) := by
  let p := (hf.max hg).height
  have hp := (hf.max hg).bound
  exact ⟨p+1, fun i ↦ (Nat.add_le_add (le_of_max_le_left (hp i))
    (le_of_max_le_right (hp i))).trans (twice _)⟩

def mul (hf : Sized s f) (hg : Sized s g) : Sized s (fun i ↦ f i * g i) := by
  let p := (hf.max hg).height
  have hp := (hf.max hg).bound
  exact ⟨p+2, fun i ↦ (Nat.mul_le_mul (le_of_max_le_left (hp i))
    (le_of_max_le_right (hp i))).trans (square p _)⟩

def pow (hf : Sized s f) (hg : Sized s g) : Sized s (fun i ↦ f i ^ g i) := by
  let p := (hf.max hg).height
  have hp := (hf.max hg).bound
  exact ⟨p+3, fun i ↦ power p _ (le_of_max_le_left (hp i)) (le_of_max_le_right (hp i))⟩

def sub (hf : Sized s f) (g : α → ℕ) : Sized s (fun i ↦ f i - g i) :=
  hf.mono fun _ ↦ Nat.sub_le ..

def factorial (hf : Sized s f) : Sized s (fun i ↦ (f i).factorial) :=
  (hf.pow hf).mono fun _ ↦ Nat.factorial_le_pow ..

def choose (hf : Sized s f) (g : α → ℕ) : Sized s (fun i ↦ (f i).choose (g i)) :=
  ((const 2).pow hf).mono fun _ ↦ Nat.choose_le_two_pow ..

end Sized

namespace Sized

variable {α : Type*} {s x y z : α → ℕ}

def pairs (hx : Sized s x) (hy : Sized s y) :
    Sized s (fun i ↦ Elementary.pairs (x i) (y i)) :=
  (hx.add (const 1)).pow ((hx.mul hy).add (const 1))

def thin (hx : Sized s x) (hy : Sized s y) :
    Sized s (fun i ↦ Elementary.thin (x i) (y i)) :=
  (const 4).pairs ((hx.max hy).add (const 1))

def comparisons (hx : Sized s x) (hy : Sized s y) (hz : Sized s z) :
    Sized s (fun i ↦ Elementary.comparisons (x i) (y i) (z i)) :=
  hz.max ((((const 3).pow hx).pow hx).pairs hy)

end Sized

section
variable {α : Type*} {s x t : α → ℕ}

def Sized.gridSample (h : Sized s t) : Sized s (fun i ↦ gridSample (t i)) := by
  have g := h.sub (fun _ ↦ 1)
  exact (h.mul ((g.thin (g.thin h)).add (.const 1))).add (.const 1)

def Sized.gridCols (h : Sized s t) : Sized s (fun i ↦ gridCols (t i)) := by
  have n := h.gridSample
  exact (((n.pow h).mul (((const 2).pow n).pow n)).mul
    ((h.mul (h.add (.const 1))).mul (((const 2).mul n).add (.const 1)))).add (.const 2)

def Sized.gridRows (h : Sized s t) : Sized s (fun i ↦ gridRows (t i)) :=
  (h.gridCols.factorial.mul h.gridSample).add (.const 2)

end

section
variable {α : Type*} {s x t : α → ℕ}

def Sized.traverseRows (h : Sized s x) : Sized s (fun i ↦ traverseRows (x i)) := by
  have t := (h.add (.const 1)).mul (h.add (.const 1))
  exact (t.mul ((t.thin (t.thin t)).add (.const 1))).add (.const 1)

def Sized.traverseCols (h : Sized s x) : Sized s (fun i ↦ traverseCols (x i)) := by
  have t := (h.add (.const 1)).mul (h.add (.const 1))
  have n := h.traverseRows
  exact ((((const 2).pow n).pow n).mul
    ((t.mul (t.add (.const 1))).mul (((const 2).mul n).add (.const 1)))).add (.const 1)

end

def Sized.fence {α : Type*} {s k : α → ℕ} (h : Sized s k) :
    Sized s (fun i ↦ fence (k i)) := by
  have r := ((h.sub (fun _ ↦ 1)).mul (((const 2).mul h).sub (fun _ ↦ 1))).add (.const 1)
  exact (((const 11).mul r).add (((const 10).mul h).add (.const 2))).add (.const 4)


namespace Sized

variable {α : Type*} {s x y z : α → ℕ}

def linked (u : Sized s x) (w : Sized s y) (p : Sized s z) :
    Sized s (fun i ↦ Elementary.linked (x i) (y i) (z i)) := by
  have one := const (s := s) 1
  have two := const (s := s) 2
  have four := const (s := s) 4
  have d := (two.mul u).mul (w.add p)
  have g := d.add (u.add p)
  have r := g.add (((two.mul p).add two).mul p)
  have N := (((two.mul w).mul ((u.add p).choose x)).mul ((u.add p).choose z))
  have len := (const 3).max ((((two.mul w).mul r).add u).max
    ((w.mul ((two.mul r).add one)).add p))
  have h := (d.comparisons len (u.add p)).mul (two.pow g)
  have height := (p.add one).mul ((two.mul p).add (const 8))
  have width := (h.add two).max ((r.add one).mul p)
  have e := (two.mul ((two.mul N).add four)).mul r
  have gap := ((two.mul ((two.mul r).add four)).add one).add ((e.add one).mul (height.add four))
  exact ((r.add one).add ((e.add one).mul width)).add (((two.mul N).add four).mul gap)

def linkSize (h : Sized s x) : Sized s (fun i ↦ Elementary.linkSize (x i)) := by
  have d := (h.fence.add (.const 1)).mul (h.fence.add (.const 1))
  exact d.gridRows.linked d.gridCols h.fence

end Sized

namespace Sized

variable {α : Type*} {s f : α → ℕ}

def returns (h : Sized s f) : Sized s (fun i ↦ Elementary.returns (f i)) :=
  (const 7).mul ((const 12).mul (((const 2).mul h).linkSize))

def rows (h : Sized s f) : Sized s (fun i ↦ Elementary.rows (f i)) :=
  ((const 3).mul h).traverseRows

def reserve (h : Sized s f) : Sized s (fun i ↦ Elementary.reserve (f i)) :=
  (h.add (((const 3).mul h).traverseCols)).add h

def contactRows (h : Sized s f) : Sized s (fun i ↦ Elementary.contactRows (f i)) :=
  (const 2).mul (h.returns.rows.mul h.returns.reserve)

def contactCols (h : Sized s f) : Sized s (fun i ↦ Elementary.contactCols (f i)) :=
  have p := h.returns
  have z := h.contactRows
  have cols := (((const 3).mul p.reserve).add p.rows).add (const 3)
  (z.comparisons cols (const 1)).mul (((const 2).mul z).add (const 1))

end Sized

namespace Sized

variable {α : Type*} {s x y t p : α → ℕ}

def routes (hz : Sized s x) (hk : Sized s y) (ht : Sized s t) :
    Sized s (fun i ↦ Elementary.routes (x i) (y i) (t i)) := by
  have b := (((const 4).mul hz).add (const 2)).mul ((const 1).add (hk.mul ((const 4).pow hz)))
  have r := ht.sub (fun _ ↦ 1)
  exact (b.pow r).mul r.factorial

def intersection (hz : Sized s x) (hk : Sized s y) (hp : Sized s p) (ht : Sized s t) :
    Sized s (fun i ↦ intersectionBound (x i) (y i) (p i) (1 / (2*(t i:ℝ)))) := by
  exact ((hk.mul hp).mul (((const 4).mul ht).pow hz)).mono fun _ ↦ (Elementary.intersection ..).le

def vertices (h : Sized s x) : Sized s (fun i ↦ Fintype.card (WallVert (x i))) :=
  ((h.mul ((const 2).mul h)).mul (.const 2)).mono fun _ ↦ vertex_count _

def arcs (h : Sized s x) : Sized s (fun i ↦ Fintype.card (WallArc (x i))) :=
  (h.vertices.mul h.vertices).mono fun _ ↦ arc_count _

end Sized

def Sized.stride {α : Type*} {s x y t : α → ℕ}
    (z : Sized s x) (n : Sized s y) (m : Sized s t) :
    Sized s (fun i ↦ Elementary.stride (x i) (y i) (t i)) :=
  (const 1).add ((((const 4).mul z).mul n).add m)

def Sized.hitting {α : Type*} {s x y t : α → ℕ}
    (q : Sized s t) (z : Sized s x) (k : Sized s y) :
    Sized s (fun i ↦ Elementary.hitting (t i) (x i) (y i)) := by
  have one := const (s := s) 1
  have two := const (s := s) 2
  have v := q.vertices
  have e := q.arcs
  have a := z.stride v ((two.mul ((two.mul e).add one)).mul (z.routes k e))
  have c := (v.add ((v.pow (const 3)).mul (z.intersection k a v))).add one
  have p := z.stride c (two.mul (z.routes k c))
  have b := z.intersection k p c
  have u := (c.add ((c.pow two).mul b)).add one
  have d := one.add (u.mul ((two.mul p).add ((b.add one).mul a)))
  exact (two.mul d).mul (d.add one)


def gridEstimate := (Sized.base (s := id (α := ℕ))).hitting
  (Sized.base.contactRows) (Sized.base.contactCols)

set_option maxRecDepth 16000 in
theorem heightLimit : gridEstimate.height ≤ 499 := by decide +kernel

public theorem estimate (q : ℕ) :
    hitting q (contactRows q) (contactCols q) ≤ tower 499 q :=
  (gridEstimate.bound q).trans (tower_height heightLimit q)

end GroupOptimization.GeneralDeltaIP.AstraWalks
