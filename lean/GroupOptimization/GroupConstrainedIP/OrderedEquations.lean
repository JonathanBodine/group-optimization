import GroupOptimization.GroupConstrainedIP.Programs.EquationPrograms
import GroupOptimization.GroupConstrainedIP.FiniteIntervals
import Challenges.GroupConstrainedIP.MinorHeight

/-!
# Theorem 10.1. Ordered equations
The bounds on all prefix row spaces are promises. No certificate is supplied or required.

After checking rational consistency, the program keeps independent equations
in order. It applies Claim 10.A before Corollary E.4 so the finite-interval
program can take integral rows and targets. The two systems have the same
affine solution set and the same final row space.

On a finite box, the recursion puts the last equation into a cyclic label
and invokes the solver for one fewer row. Lemma 10.3 then allows a secant
search to restore the exact target. The base case calls Theorem 1.1.
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open Polyhedra IP GroupSFM.Machine Circuits Matrix

namespace OrderedRow

variable {k : ℕ}

/-- Theorem 10.1 clears the positive denominator only when testing wᵢx = tᵢ.
A recession direction must annihilate each added row. -/
def Correct (I : Center.Data) (rows : Fin k → OrderedRow I.n) : Answer I.n → Prop :=
  Outcome
    (fun x ↦ I.problem.Feasible x ∧
      ∀ j, ((rows j).den : ℤ) * ((rows j).w ⬝ᵥ x) = (rows j).num)
    (fun d ↦ I.sys.Recession d ∧ evaluate I.L.γ d = 0 ∧ ∀ j, (rows j).w ⬝ᵥ d = 0)
    (evaluate I.c.val)

end OrderedRow

open GroupSFM
open scoped Classical

local notation "PB" => EquationProgram.Bound
local notation "Fast" => EquationProgram.Fast
local notation "envOf" => EquationProgram.env

/-! ### Restoring one equation

The two endpoints of a secant are always cheapest at their levels. Lemma
10.3 lets us evaluate the secant where it crosses an admissible level.
On a supporting secant, the digit perturbation forces the entire convex
combination at that level to be a single integer point. -/

namespace orderedEquations_aux_search

open Stages Stages.Activity

variable {n M : ℕ} {X : Set (Vec ℤ n)} {w x y z c : Vec ℤ n} {t : ℤ}

def Slice (X : Set (Vec ℤ n)) (w : Vec ℤ n) (M : ℕ) :=
  ∀ r, Aligned X w r M → ∀ p ∈ convexHull ℝ (intVec ℝ '' X),
    intVec ℝ w ⬝ᵥ p = r →
    p ∈ convexHull ℝ {u ∈ intVec ℝ '' X | intVec ℝ w ⬝ᵥ u = r}

def blend (w : Vec ℤ n) (t : ℤ) (x y : Vec ℤ n) : Vec ℤ n :=
  fun j ↦ ((rowMap w y - t) * x j + (t - rowMap w x) * y j) /
    (rowMap w y - rowMap w x)

private theorem onFace {S : Set (Vec ℤ n)} {p : Vec ℝ n} {v : ℤ}
    (hp : p ∈ convexHull ℝ (intVec ℝ '' S))
    (h : ∀ x ∈ S, v ≤ rowMap c x) :
    (v : ℝ) ≤ intVec ℝ c ⬝ᵥ p ∧
    (intVec ℝ c ⬝ᵥ p = v →
      p ∈ convexHull ℝ (intVec ℝ '' {x ∈ S | rowMap c x = v})) := by
  let F := convexHull ℝ (intVec ℝ '' {x ∈ S | rowMap c x = v})
  let Y := {p : Vec ℝ n | (v : ℝ) ≤ intVec ℝ c ⬝ᵥ p ∧ (intVec ℝ c ⬝ᵥ p = v → p ∈ F)}
  have sub : intVec ℝ '' S ⊆ Y := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [Y,Set.mem_ofPred,← cast_row,Int.cast_le,Int.cast_inj]
    exact ⟨h x hx,fun e ↦ subset_convexHull ℝ _ ⟨x,⟨hx,e⟩,rfl⟩⟩
  refine convexHull_min sub (convex_iff_forall_pos.mpr ?_) hp
  rintro a ⟨ha,ea⟩ b ⟨hb,eb⟩ u z hu hz hsum
  simp only [Y,Set.mem_ofPred,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left ha hu.le
  have h₂ := mul_le_mul_of_nonneg_left hb hz.le
  have h₃ := congrArg (· * (v : ℝ)) hsum
  constructor
  · linarith
  intro he
  exact convex_convexHull ℝ _ (ea (le_antisymm
    ((mul_le_mul_iff_right₀ hu).mp (by linarith)) ha))
    (eb (le_antisymm ((mul_le_mul_iff_right₀ hz).mp (by linarith)) hb)) hu.le hz.le hsum

private theorem Slice.chord (h : Slice X w M) (ha : Aligned X w t M)
    (hx : x ∈ X) (hy : y ∈ X) (hl : rowMap w x ≤ t) (hu : t ≤ rowMap w y)
    (gap : rowMap w x < rowMap w y) {v : ℤ} (hc : ∀ u ∈ X, rowMap w u = t → v ≤ rowMap c u) :
    0 ≤ (rowMap w y - t) * (rowMap c x - v) + (t - rowMap w x) * (rowMap c y - v) ∧
    (rowMap c x = v → rowMap c y = v →
      (∀ u ∈ X, ∀ u' ∈ X, rowMap c u = v → rowMap c u' = v →
        rowMap w u = t → rowMap w u' = t → u = u') →
      blend w t x y ∈ X ∧ rowMap c (blend w t x y) = v ∧ rowMap w (blend w t x y) = t) := by
  let d := (rowMap w y : ℝ) - rowMap w x
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast gap)
  let a := ((rowMap w y : ℝ) - t) / d
  let b := ((t : ℝ) - rowMap w x) / d
  have hs : a + b = 1 := by
    unfold a b
    rw [← add_div,sub_add_sub_cancel,div_self hd.ne']
  let p := a • intVec ℝ x + b • intVec ℝ y
  have hp : p ∈ convexHull ℝ (intVec ℝ '' X) :=
    convex_convexHull ℝ (intVec ℝ '' X) (subset_convexHull ℝ (intVec ℝ '' X) ⟨x,hx,rfl⟩)
      (subset_convexHull ℝ (intVec ℝ '' X) ⟨y,hy,rfl⟩)
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hu)) hd.le)
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl)) hd.le) hs
  have cost (c : Vec ℤ n) : intVec ℝ c ⬝ᵥ p = a * rowMap c x + b * rowMap c y := by
    simp only [p,dotProduct_add,dotProduct_smul,smul_eq_mul,cast_row]
  have ht : intVec ℝ w ⬝ᵥ p = t := by
    rw [cost]
    unfold a b
    field_simp
    unfold d
    ring
  let S := {u ∈ X | rowMap w u = t}
  have mem : p ∈ convexHull ℝ (intVec ℝ '' S) := by
    refine convexHull_mono ?_ (h t ha p hp ht)
    rintro _ ⟨⟨u,hu,rfl⟩,he⟩
    rw [← cast_row,Int.cast_inj] at he
    exact ⟨u,⟨hu,he⟩,rfl⟩
  obtain ⟨le,eq⟩ := onFace (v := v) (c := c) mem (fun _ hu ↦ hc _ hu.1 hu.2)
  constructor
  · rw [cost] at le
    unfold a b at le
    field_simp at le
    unfold d at le
    apply (Int.cast_nonneg_iff (R := ℝ)).mp
    push_cast
    linarith
  intro ex ey unique
  have hf := eq (by rw [cost,ex,ey,← add_mul,hs,one_mul])
  obtain ⟨q,u,⟨⟨hu,hw⟩,hc'⟩,rfl⟩ := convexHull_nonempty_iff.mp ⟨p,hf⟩
  have e : p = intVec ℝ u := by
    have sub : intVec ℝ '' {x ∈ S | rowMap c x = v} ⊆ {intVec ℝ u} := by
      rintro _ ⟨z,⟨⟨hz,hz'⟩,ez⟩,rfl⟩
      rw [unique _ hz _ hu ez hc' hz' hw]
      exact Set.mem_singleton _
    simpa only [convexHull_singleton,Set.mem_singleton_iff] using convexHull_mono sub hf
  suffices blend w t x y = u by rw [this]; exact ⟨hu,hc',hw⟩
  funext j
  apply Int.ediv_eq_of_eq_mul_right (sub_pos.mpr gap).ne'
  have he := congrFun e j
  simp only [p,Pi.add_apply,Pi.smul_apply,smul_eq_mul,intVec,a,b] at he
  field_simp at he
  unfold d at he
  apply Int.cast_injective (α := ℝ)
  push_cast
  linarith

end orderedEquations_aux_search

namespace orderedEquations_aux_search

open Stages Stages.Activity

/-- A deterministic adaptive query algorithm of depth at most k. -/
inductive Queries (I O R : Type) : ℕ → Type where
  | done {k} (r : R) : Queries I O R k
  | ask {k} (i : I) (next : O → Queries I O R k) : Queries I O R (k + 1)

namespace Queries

variable {I O R U V S : Type} {k j : ℕ}

/-- Interpret a query algorithm with a given oracle. -/
def run (oracle : I → O) : {k : ℕ} → Queries I O R k → R
  | _, .done r => r
  | _, .ask i next => run oracle (next (oracle i))

end Queries

/-- Calls with integral costs on the same n coordinates. -/
abbrev Optimization (n : ℕ) :=
  Queries (Vec ℤ n) (Option (Vec ℤ n)) (Option (Vec ℤ n))

namespace Optimization

variable {n : ℕ}

/-- Feasible and no costlier than any other candidate. -/
def Best (X : Set (Vec ℤ n)) (c x : Vec ℤ n) : Prop :=
  x ∈ X ∧ ∀ y ∈ X, rowMap c x ≤ rowMap c y

/-- Specification for optimization on a finite domain. -/
def Optimum (X : Set (Vec ℤ n)) (c : Vec ℤ n) : Option (Vec ℤ n) → Prop
  | none => ∀ x, x ∉ X
  | some x => Best X c x

/-- Oracle contract. Different optimal points are allowed for tied costs. -/
def Optimizes (X : Set (Vec ℤ n)) (oracle : Vec ℤ n → Option (Vec ℤ n)) : Prop :=
  ∀ c, Optimum X c (oracle c)

end Optimization

open Optimization Queries
variable {n M : ℕ} {X : Set (Vec ℤ n)} {c w x y z : Vec ℤ n} {t a b : ℤ}

/-- Integral linear combination of objective and level. -/
def tilt (a b : ℤ) (c w : Vec ℤ n) : Vec ℤ n := a • c + b • w

theorem tilt_value (a b : ℤ) (c w x : Vec ℤ n) :
    rowMap (tilt a b c w) x = a * rowMap c x + b * rowMap w x := by
  simp only [evaluate_int,tilt,add_dotProduct,smul_dotProduct,smul_eq_mul]

/-- A point is cheapest among all points of its own level. -/
def Cheapest (X : Set (Vec ℤ n)) (c w x : Vec ℤ n) : Prop :=
  x ∈ X ∧ ∀ z ∈ X, rowMap w z = rowMap w x → rowMap c x ≤ rowMap c z

theorem cheapest_tilt (ha : 0 < a) (h : Cheapest X c w x) :
    Cheapest X (tilt a b c w) w x := by
  refine ⟨h.1, fun z hz he ↦ ?_⟩
  rw [tilt_value, tilt_value, he]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (h.2 _ hz he) ha.le) _

theorem cheapest_of_tilt (ha : 0 < a) (h : Best X (tilt a b c w) x) :
    Cheapest X c w x := by
  refine ⟨h.1, fun z hz he ↦ ?_⟩
  have hh := h.2 _ hz
  rwa [tilt_value, tilt_value, he, add_le_add_iff_right, mul_le_mul_iff_right₀ ha] at hh

/-- Integral cost with equal values at x and y. -/
def secant (c w x y : Vec ℤ n) : Vec ℤ n :=
  tilt (rowMap w y - rowMap w x) (rowMap c x - rowMap c y) c w

theorem secant_eq (c w x y : Vec ℤ n) :
    rowMap (secant c w x y) x = rowMap (secant c w x y) y := by
  rw [secant, tilt_value, tilt_value]
  ring

theorem at_point (h : Aligned X w t M) (hx : x ∈ X) :
    Aligned X w (rowMap w x) M := by
  intro z hz
  simpa using dvd_sub (h z hz) (h x hx)

private theorem nonneg_chord (h : Slice X w M) (ha : Aligned X w t M)
    (hz : Cheapest X c w z) (hx : x ∈ X) (hy : y ∈ X)
    (hl : rowMap w x ≤ rowMap w z) (hu : rowMap w z ≤ rowMap w y) :
    0 ≤ (rowMap w y - rowMap w z) * (rowMap c x - rowMap c z) +
      (rowMap w z - rowMap w x) * (rowMap c y - rowMap c z) := by
  rcases (hl.trans hu).eq_or_lt with eq|gap
  · have he := le_antisymm hl (hu.trans eq.ge)
    rw [eq,← he,eq]
    simp
  exact (h.chord (at_point ha hz.1) hx hy hl hu gap (c := c) (v := rowMap c z)
    (fun _ hv he ↦ hz.2 _ hv he)).1

/-- Improvement in the tilted objective always shrinks the bracket. -/
theorem Slice.inside (h : Slice X w M) (ha : Aligned X w t M)
    (hx : Cheapest X c w x) (hy : Cheapest X c w y) (hz : z ∈ X)
    (hxy : rowMap w x < rowMap w y)
    (improve : rowMap (secant c w x y) z < rowMap (secant c w x y) x) :
    rowMap w x < rowMap w z ∧ rowMap w z < rowMap w y := by
  have gap := sub_pos.mpr hxy
  have neg := sub_neg.mpr improve
  have he := secant_eq c w x y
  unfold secant at he
  constructor
  · by_contra! hlow
    have hh := nonneg_chord h ha (cheapest_tilt (b := rowMap c x - rowMap c y) gap hx)
      hz hy.1 hlow hxy.le
    rw [← he, sub_self, mul_zero, add_zero] at hh
    exact (mul_neg_of_pos_of_neg gap neg).not_ge hh
  · by_contra! hhigh
    have hh := nonneg_chord h ha (cheapest_tilt (b := rowMap c x - rowMap c y) gap hy)
      hx.1 hz hxy.le hhigh
    rw [← he, sub_self, mul_zero, zero_add] at hh
    exact (mul_neg_of_pos_of_neg gap neg).not_ge hh

/-- A supporting chord computes an exact optimum by integer division. -/
theorem Slice.support (h : Slice X w M) (ha : Aligned X w t M)
    (inj : Set.InjOn (rowMap c) X) (hx : x ∈ X) (hy : y ∈ X)
    (hl : rowMap w x < t) (hu : t < rowMap w y)
    (hs : ∀ z ∈ X, rowMap (secant c w x y) x ≤ rowMap (secant c w x y) z) :
    Best {z ∈ X | rowMap w z = t} c (blend w t x y) := by
  let d := secant c w x y
  have gap := sub_pos.mpr (hl.trans hu)
  have unique : ∀ z ∈ X, ∀ z' ∈ X, rowMap d z = rowMap d x → rowMap d z' = rowMap d x →
      rowMap w z = t → rowMap w z' = t → z = z' := by
    intro z hz z' hz' ez ez' h₁ h₂
    have he := ez.trans ez'.symm
    unfold d secant at he
    rw [tilt_value, tilt_value, h₁, h₂, add_left_inj, mul_right_inj' gap.ne'] at he
    exact inj hz hz' he
  obtain ⟨hz,ez,he⟩ := (h.chord ha hx hy hl.le hu.le (hl.trans hu)
    (c := d) (v := rowMap d x) (fun _ hv _ ↦ hs _ hv)).2 rfl (secant_eq c w x y).symm unique
  have best := cheapest_of_tilt gap
    (b := rowMap c x - rowMap c y) (c := c) (w := w) (x := blend w t x y)
    (X := X) ⟨hz, fun _ hv ↦ ez.le.trans (hs _ hv)⟩
  exact ⟨⟨hz, he⟩, fun _ hv ↦ best.2 _ hv.1 (hv.2.trans he.symm)⟩

variable {n M R : ℕ} {X : Set (Vec ℤ n)} {c w x y : Vec ℤ n} {t K : ℤ}
variable {oracle : Vec ℤ n → Option (Vec ℤ n)}

/-- The level set requested by the next optimization. -/
def fiber (X : Set (Vec ℤ n)) (w : Vec ℤ n) (t : ℤ) : Set (Vec ℤ n) :=
  {z ∈ X | rowMap w z = t}

theorem Cheapest.best (h : Cheapest X c w x) (he : rowMap w x = t) :
    Best (fiber X w t) c x :=
  ⟨⟨h.1, he⟩, fun _ hz ↦ h.2 _ hz.1 (hz.2.trans he.symm)⟩

/-- The target is strictly between the two endpoint levels. Only one
recursive call can be made for any answer. -/
def search (c w : Vec ℤ n) (t : ℤ) : (k : ℕ) → Vec ℤ n → Vec ℤ n → Optimization n k
  | 0, _, _ => .done none
  | k + 1, x, y =>
    let d := secant c w x y
    .ask d fun reply ↦ match reply with
    | none => .done none
    | some z =>
      if rowMap d z < rowMap d x then
        if rowMap w z = t then .done (some z)
        else if rowMap w z < t then search c w t k z y
        else search c w t k x z
      else .done (some (orderedEquations_aux_search.blend w t x y))

/-- Each improvement uses one call and decreases the remaining level gap
by at least one. The fuel-zero fallback is unreachable. -/
theorem Slice.search_correct (h : Slice X w M) (ha : Aligned X w t M)
    (inj : Set.InjOn (rowMap c) X) (solve : Optimizes X oracle)
    (hx : Cheapest X c w x) (hy : Cheapest X c w y)
    (hl : rowMap w x < t) (hu : t < rowMap w y)
    (gap : rowMap w y - rowMap w x ≤ (R : ℤ)) :
    Optimum (fiber X w t) c (run oracle (search c w t R x y)) := by
  induction R generalizing x y with
  | zero => omega
  | succ k ih =>
    rw [search, run]
    let d := secant c w x y
    have hopt := solve d
    rw [show secant c w x y = d from rfl]
    cases he : oracle d with
    | none =>
      rw [he] at hopt
      exact (hopt x hx.1).elim
    | some z =>
      rw [he] at hopt
      change Best X d z at hopt
      dsimp only
      split
      next improve =>
        have hz := cheapest_of_tilt (sub_pos.mpr (hl.trans hu))
          (b := rowMap c x - rowMap c y) (c := c) (w := w) hopt
        obtain ⟨hzl, hzu⟩ := h.inside ha hx hy hopt.1 (hl.trans hu) improve
        split
        next eq => exact hz.best eq
        next hn =>
          split
          next lt => exact ih hz hy lt hu (by omega)
          next ge => exact ih hx hz hl (by omega) (by omega)
      next no =>
        exact h.support ha inj hx.1 hy.1 hl hu
          (fun v hv ↦ (le_of_not_gt no).trans (hopt.2 v hv))

/-- A strict upper bound on differences of the tie-breaking objective. -/
def Margin (X : Set (Vec ℤ n)) (c : Vec ℤ n) (K : ℤ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, rowMap c y - rowMap c x < K

/-- A bound on the spread of levels, used only to limit the search depth. -/
def Range (X : Set (Vec ℤ n)) (w : Vec ℤ n) (R : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, rowMap w y - rowMap w x ≤ (R : ℤ)

theorem Margin.left (h : Margin X c K) (hx : Best X (tilt 1 K c w) x) :
    ∀ y ∈ X, rowMap w x ≤ rowMap w y := by
  intro y hy
  have h₁ := h x hx.1 y hy
  have h₂ := h x hx.1 x hx.1
  have h₃ := hx.2 y hy
  rw [tilt_value, tilt_value, one_mul, one_mul] at h₃
  by_contra! hlt
  have h₄ := mul_le_mul_of_nonneg_left
    (show 1 ≤ rowMap w x - rowMap w y by omega) (show 0 ≤ K by omega)
  rw [mul_one, mul_sub] at h₄
  omega

theorem Margin.right (h : Margin X c K) (hy : Best X (tilt 1 (-K) c w) y) :
    ∀ x ∈ X, rowMap w x ≤ rowMap w y := by
  intro x hx
  have h₁ := h y hy.1 x hx
  have h₂ := h y hy.1 y hy.1
  have h₃ := hy.2 x hx
  rw [tilt_value, tilt_value, one_mul, one_mul, neg_mul, neg_mul] at h₃
  by_contra! hlt
  have h₄ := mul_le_mul_of_nonneg_left
    (show 1 ≤ rowMap w x - rowMap w y by omega) (show 0 ≤ K by omega)
  rw [mul_one, mul_sub] at h₄
  omega

/-- First ask for the extreme levels. Then restore the equation by search. -/
def restore (c w : Vec ℤ n) (t K : ℤ) (R : ℕ) : Optimization n (R + 2) :=
  .ask (tilt 1 K c w) fun left ↦ match left with
  | none => .done none
  | some x =>
    .ask (tilt 1 (-K) c w) fun right ↦ match right with
    | none => .done none
    | some y =>
      if t < rowMap w x ∨ rowMap w y < t then .done none
      else if rowMap w x = t then .done (some x)
      else if rowMap w y = t then .done (some y)
      else search c w t R x y

/-- Feasibility detection and exact optimization by at most R+2 calls. -/
theorem Slice.restore_correct (h : Slice X w M) (ha : Aligned X w t M)
    (inj : Set.InjOn (rowMap c) X) (margin : Margin X c K) (range : Range X w R)
    (solve : Optimizes X oracle) :
    Optimum (fiber X w t) c (run oracle (restore c w t K R)) := by
  rw [restore, run]
  have lx := solve (tilt 1 K c w)
  have ry := solve (tilt 1 (-K) c w)
  cases ex : oracle (tilt 1 K c w) with
  | none =>
    rw [ex] at lx
    exact fun z hz ↦ lx z hz.1
  | some x =>
    rw [ex] at lx
    change Best X _ x at lx
    have hx := cheapest_of_tilt one_pos lx
    dsimp only [run]
    cases ey : oracle (tilt 1 (-K) c w) with
    | none =>
      rw [ey] at ry
      exact (ry x hx.1).elim
    | some y =>
      rw [ey] at ry
      change Best X _ y at ry
      have hy := cheapest_of_tilt one_pos ry
      dsimp only
      split
      next bad =>
        change ∀ z, z ∉ fiber X w t
        rintro z ⟨hz, he⟩
        have := margin.left lx z hz
        have := margin.right ry z hz
        omega
      next good =>
        split
        next eq => exact hx.best eq
        next neq =>
          split
          next eq => exact hy.best eq
          next neq' =>
            exact h.search_correct ha inj solve hx hy (by omega) (by omega)
              (range x hx.1 y hy.1)

variable {n M R H : ℕ} {X : Set (Vec ℤ n)} {c w x y : Vec ℤ n} {t β : ℤ}

/-- Coordinate spread of a feasible set. -/
def Width (X : Set (Vec ℤ n)) (R : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ j, |x j - y j| ≤ (R : ℤ)

/-- Place values from the least significant digit to the most significant. -/
def digits (n : ℕ) (β : ℤ) : Vec ℤ n := fun i ↦ β ^ i.val

theorem digits_succ (β : ℤ) (x : Vec ℤ (n + 1)) :
    rowMap (digits (n + 1) β) x =
      x 0 + β * rowMap (digits n β) (fun j ↦ x j.succ) := by
  simp only [evaluate_int,digits,dotProduct]
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, one_mul]
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ by ring)

/-- Differences change the digit perturbation by strictly less than βⁿ. -/
theorem digits_small (hb : 0 < β) (hx : ∀ j, |x j| < β) :
    |rowMap (digits n β) x| < β ^ n := by
  induction n with
  | zero => simp [evaluate_int,dotProduct]
  | succ n ih =>
    have h := ih (x := fun j ↦ x j.succ) (fun j ↦ hx j.succ)
    rw [digits_succ, pow_succ']
    apply lt_of_le_of_lt (abs_add_le ..)
    rw [abs_mul, abs_of_pos hb]
    have hle := mul_le_mul_of_nonneg_left
      (show |rowMap (digits n β) (fun j ↦ x j.succ)| ≤ β ^ n - 1 by omega) hb.le
    rw [mul_sub, mul_one] at hle
    have := hx 0
    omega

/-- The only small digit difference encoding zero is the zero vector. -/
theorem digits_zero (hb : 0 < β) (hx : ∀ j, |x j| < β)
    (he : rowMap (digits n β) x = 0) : x = 0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [digits_succ] at he
    have hd : β ∣ x 0 := ⟨-rowMap (digits n β) (fun j ↦ x j.succ), by rw [mul_neg]; omega⟩
    have h₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      apply Int.ofNat_lt.mp
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hb]
      exact hx 0)
    rw [h₀, zero_add, mul_eq_zero, or_iff_right hb.ne'] at he
    have ht := ih (x := fun j ↦ x j.succ) (fun j ↦ hx j.succ) he
    funext i
    exact Fin.cases h₀ (fun j ↦ congrFun ht j) i

/-- Give the primary objective weight βⁿ and use the remaining digits to break ties. -/
def uniqueCost (R : ℕ) (c : Vec ℤ n) : Vec ℤ n :=
  let β : ℤ := R + 1
  tilt (β ^ n) 1 c (digits n β)

theorem Width.strict (h : Width X R) (hx : x ∈ X) (hy : y ∈ X)
    (hc : rowMap c x < rowMap c y) :
    rowMap (uniqueCost R c) x < rowMap (uniqueCost R c) y := by
  let β : ℤ := R + 1
  have hb : 0 < β := by unfold β; omega
  have small := digits_small (x := x - y) hb (fun j ↦ by
    rw [Pi.sub_apply]
    exact lt_of_le_of_lt (h _ hx _ hy j) (by unfold β; omega))
  rw [map_sub] at small
  have hd := (abs_lt.mp small).2
  have gap := mul_le_mul_of_nonneg_left
    (show 1 ≤ rowMap c y - rowMap c x by omega) (pow_pos hb n).le
  rw [mul_one, mul_sub] at gap
  change rowMap (tilt (β ^ n) 1 c (digits n β)) x <
    rowMap (tilt (β ^ n) 1 c (digits n β)) y
  rw [tilt_value, tilt_value, one_mul, one_mul]
  omega

theorem Width.injective (h : Width X R) (c : Vec ℤ n) :
    Set.InjOn (rowMap (uniqueCost R c)) X := by
  intro x hx y hy he
  rcases lt_trichotomy (rowMap c x) (rowMap c y) with hc | hc | hc
  · exact ((h.strict hx hy hc).ne he).elim
  · unfold uniqueCost at he
    dsimp only at he
    rw [tilt_value, tilt_value, hc, add_right_inj, one_mul, one_mul] at he
    apply sub_eq_zero.mp
    exact digits_zero (β := (R : ℤ) + 1) (by omega)
      (fun j ↦ by rw [Pi.sub_apply]; have := h _ hx _ hy j; omega)
      (by rw [map_sub, he, sub_self])
  exact ((h.strict hy hx hc).ne he.symm).elim

/-- An extra unit dominates all differences of this objective on the box. -/
def margin (R : ℕ) (c : Vec ℤ n) : ℤ :=
  (R : ℤ) * (∑ j, |c j|) + 1

theorem Width.margin (h : Width X R) (c : Vec ℤ n) : Margin X c (orderedEquations_aux_search.margin R c) := by
  intro x hx y hy
  rw [← map_sub]
  apply lt_of_le_of_lt (le_abs_self _)
  unfold orderedEquations_aux_search.margin
  rw [Finset.mul_sum]
  refine lt_of_le_of_lt ?_ (lt_add_of_pos_right _ one_pos)
  change |∑ j, c j * (y j - x j)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ hy _ hx j) (abs_nonneg _)

/-- The actual one-equation reduction, taking arbitrary integral input costs. -/
def impose (R H : ℕ) (w : Vec ℤ n) (t : ℤ) (c : Vec ℤ n) : Optimization n (H + 2) :=
  let d := uniqueCost R c
  restore d w t (margin R d) H

theorem Slice.impose_correct (h : Slice X w M) (ha : Aligned X w t M)
    (width : Width X R) (range : Range X w H)
    {oracle : Vec ℤ n → Option (Vec ℤ n)} (solve : Optimizes X oracle) :
    Optimizes (fiber X w t) (fun c ↦ run oracle (impose R H w t c)) := by
  intro c
  have best := h.restore_correct ha (width.injective c) (width.margin _) range solve
  unfold impose
  dsimp only
  cases he : run oracle (restore (uniqueCost R c) w t (margin R (uniqueCost R c)) H) with
  | none => rwa [he] at best
  | some x =>
    rw [he] at best
    change Best (fiber X w t) _ x at best
    refine ⟨best.1, fun y hy ↦ le_of_not_gt fun lt ↦ ?_⟩
    exact (width.strict hy.1 best.1.1 lt).not_ge (best.2 y hy)

structure Bracket (n : ℕ) where
  x : Vec ℤ n
  y : Vec ℤ n
  active : Bool
  hit : Bool
  blend : Bool

namespace Bracket

variable {n : ℕ} (o : Vec ℤ n → Option (Vec ℤ n)) (c w : Vec ℤ n) (t : ℤ)

def start (x y : Vec ℤ n) : Bracket n := ⟨x,y,true,false,false⟩

def accept (s : Bracket n) (d : Vec ℤ n) (a : Option (Vec ℤ n)) : Bracket n :=
  let z := a.getD 0
  if s.active then
    if a.isSome then
      if rowMap d z < rowMap d s.x then
        if rowMap w z = t then ⟨z,z,false,true,false⟩
        else if rowMap w z < t then start z s.y
        else start s.x z
      else ⟨s.x,s.y,false,false,true⟩
    else ⟨s.x,s.y,false,false,false⟩
  else s

def advance (s : Bracket n) : Bracket n :=
  let d := secant c w s.x s.y
  s.accept w t d (o d)

def result (s : Bracket n) : Option (Vec ℤ n) :=
  if s.hit then some s.x
  else if s.blend then some (orderedEquations_aux_search.blend w t s.x s.y)
  else none

theorem stopped (s : Bracket n) (hs : s.active = false) (k : ℕ) :
    (advance o c w t)^[k] s = s := by
  apply Function.iterate_fixed
  simp [advance,accept,hs]

theorem agrees (k : ℕ) (x y : Vec ℤ n) :
    result w t ((advance o c w t)^[k] (start x y)) = run o (search c w t k x y) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,search,run]
    simp only [advance,accept,start,ite_true]
    rcases Option.eq_none_or_eq_some (o (secant c w x y)) with he | ⟨z,he⟩
    · simp only [he,Option.isSome_none,Bool.false_eq_true,ite_false]
      rw [stopped o c w t _ rfl]
      rfl
    · simp only [he,Option.isSome_some,Option.getD_some,ite_true]
      split
      · split
        · rw [stopped o c w t _ rfl]
          rfl
        · split
          · exact ih _ _
          · exact ih _ _
      · rw [stopped o c w t _ rfl]
        rfl

theorem retained {P : Vec ℤ n → Prop} (ho : ∀ d z, o d = some z → P z)
    {x y : Vec ℤ n} (hx : P x) (hy : P y) (k : ℕ) :
    let s := (advance o c w t)^[k] (start x y)
    P s.x ∧ P s.y := by
  induction k with
  | zero => exact ⟨hx,hy⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let s := (advance o c w t)^[k] (start x y)
    change P (advance o c w t s).x ∧ P (advance o c w t s).y
    change P s.x ∧ P s.y at ih
    simp only [advance]
    cases he : o (secant c w s.x s.y) with
    | none =>
      simp only [accept, Option.isSome_none, Bool.false_eq_true, ite_false]
      split <;> exact ih
    | some z =>
      have hz := ho _ _ he
      simp only [accept, Option.isSome_some, Option.getD_some, ite_true]
      split_ifs <;> first | exact ih | exact ⟨hz,hz⟩ | exact ⟨hz,ih.2⟩ | exact ⟨ih.1,hz⟩

end Bracket

def resolve (w : Vec ℤ n) (t : ℤ) (a b s : Option (Vec ℤ n)) : Option (Vec ℤ n) :=
  let x := a.getD 0
  let y := b.getD 0
  if a.isSome ∧ b.isSome then
    if t < rowMap w x ∨ rowMap w y < t then none
    else if rowMap w x = t then a
    else if rowMap w y = t then b
    else s
  else none

theorem resolve_restore (o : Vec ℤ n → Option (Vec ℤ n)) (c w : Vec ℤ n) (t K : ℤ) (H : ℕ) :
    let a := o (tilt 1 K c w)
    let b := o (tilt 1 (-K) c w)
    resolve w t a b (run o (search c w t H (a.getD 0) (b.getD 0))) =
      run o (restore c w t K H) := by
  simp only [restore,run]
  cases o (tilt 1 K c w) with
  | none => rfl
  | some x =>
    simp only [run]
    cases o (tilt 1 (-K) c w) <;> simp [resolve,run]
    split_ifs <;> rfl

end orderedEquations_aux_search

namespace EquationProgram.Fast

open EquationProgram.Bound

variable {Ω : Type*} {m n : Ω → ℕ} {x y : Ω → Value}

private theorem words (h : Fast m x y) :
    PB m (fun i ↦ (x i).words) (fun i ↦ (y i).words) := by
  obtain ⟨_,_,he,ht,_⟩ := h
  exact ht.mono fun i ↦ (he i).sized.2.2.2.1

private theorem width (h : Fast m x y) :
    PB m (fun i ↦ (x i).words + (x i).width) (fun i ↦ (y i).width) := by
  obtain ⟨_,_,he,_,hb⟩ := h
  exact hb.mono fun i ↦ (he i).sized.2.2.2.2

private theorem fold {s : Ω → ℕ → Value}
    (count : Fast m x (fun i ↦ .idx (n i)))
    (init : Fast m x (fun i ↦ s i 0))
    (sw : ∀ i j, (s i j).words = (s i 0).words)
    (sb : ∃ B, PB m (fun i ↦ (x i).words + (x i).width) B ∧ ∀ i j, (s i j).width ≤ B i)
    (body : Fast (fun i : Steps n ↦ m i.1)
      (fun i ↦ .pair (x i.1) (.pair (.idx i.2.val) (s i.1 i.2.val)))
      (fun i ↦ s i.1 (i.2.val+1))) :
    Fast m x (fun i ↦ s i (n i)) := by
  let f := (@Sigma.fst Ω (fun u ↦ Fin (n u)))
  let src := fun i : Steps n ↦ Value.pair (x i.1) (.pair (.idx i.2.val) (s i.1 i.2.val))
  have hn := count.words.mono (x := n) fun _ ↦ Nat.le_succ _
  obtain ⟨B,hB,hbs⟩ := sb
  have w : PB (fun i ↦ m (f i)) (fun i ↦ (x (f i)).words) (fun i ↦ (src i).words) := by
    refine ((base.add (((hn.pull f).add (init.words.pull f)).add (.const 1))).add
      (.const 1)).mono fun i ↦ ?_
    simp only [f,src,Value.words,sw i.1 i.2.val]
    omega
  have b : PB (fun i ↦ m (f i)) (fun i ↦ (x (f i)).words + (x (f i)).width)
      (fun i ↦ (src i).words + (src i).width) := by
    refine (w.enlarge (fun _ ↦ Nat.le_add_right ..)).add
      ((base.maxB (hB.pull f)).mono fun i ↦ ?_)
    exact max_le_max (Nat.le_add_left ..) (max_le (Nat.zero_le _) (hbs _ _))
  obtain ⟨p,a,ha,at',ab⟩ := count
  obtain ⟨q,d,hd,dt,db⟩ := init
  obtain ⟨r,c,hc,ct,cb⟩ := body
  let costs := fun u j ↦ c ⟨u,j⟩
  have tm : PB m (fun u ↦ (x u).words) (fun u ↦ (Cost.many (costs u)).time) := by
    obtain ⟨e,C,he,le⟩ := w.comp ct
    have h : PB m (fun u ↦ (x u).words) (fun u ↦ C (m u) * ((x u).words + 2)^e (m u)) :=
      ⟨e,C,he,fun _ ↦ le_rfl⟩
    refine (hn.mul h).mono (x := fun u ↦ ∑ i, (costs u i).time) (fun u ↦ ?_) |>.add
      (((hn.add (.const 1)).mul (hn.add (.const 1))).mono fun _ ↦ (pow_two _).le)
    simpa only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i : Fin (n u) ↦ fun _ ↦ le ⟨u,i⟩
  have bm : PB m (fun u ↦ (x u).words + (x u).width) (fun u ↦ (Cost.many (costs u)).bits) := by
    obtain ⟨e,C,he,le⟩ := b.comp cb
    exact ⟨e,C,he,fun u ↦ Finset.sup_le (s := Finset.univ) fun i _ ↦ le ⟨u,i⟩⟩
  exact ⟨.loop p q r,_,fun u ↦ .loop (y := s u) (ha u) (hd u) (fun i ↦ hc ⟨u,i⟩),
    (at'.add ((dt.add tm).add (.const 1))).add (.const 1),ab.maxB (db.maxB bm)⟩

end EquationProgram.Fast

namespace orderedEquations_aux_search
open Stages

def point {n : ℕ} (a : Option (Vec ℤ n)) : Value :=
  .pair (.bit a.isSome) (.heights (a.getD 0))

def bracket {n : ℕ} (s : Bracket n) : Value :=
  .pair (.pair (.heights s.x) (.heights s.y))
    (.pair (.bit s.active) (.pair (.bit s.hit) (.bit s.blend)))

open GroupSFM.Machine.Run

section
variable {Ω : Type*} {E : Env Ω} {n R : Ω → ℕ}
  {a b t : Ω → ℤ} {c w x y : ∀ u, Vec ℤ (n u)}

theorem tiltZ (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u)))
    (hc : SP E (fun u ↦ .heights (c u))) (hw : SP E (fun u ↦ .heights (w u))) :
    SP E (fun u ↦ .heights (tilt (a u) (b u) (c u) (w u))) := by
  refine hc.len.vector fun _ l hi ↦ ?_
  refine (((ha.pull l).mulQ ((hc.pull l).entry hi)).addQ
    ((hb.pull l).mulQ ((hw.pull l).entry hi))).congr fun _ ↦ ?_
  simp [tilt]

theorem secantZ (hc : SP E (fun u ↦ .heights (c u))) (hw : SP E (fun u ↦ .heights (w u)))
    (hx : SP E (fun u ↦ .heights (x u))) (hy : SP E (fun u ↦ .heights (y u))) :
    SP E (fun u ↦ .heights (secant (c u) (w u) (x u) (y u))) :=
  tiltZ ((hw.dotZ hy).subZ (hw.dotZ hx)) ((hc.dotZ hx).subZ (hc.dotZ hy)) hc hw

theorem uniquePrice (hc : SP E (fun u ↦ .heights (c u))) (hr : SP E (fun u ↦ .idx (R u))) :
    SP E (fun u ↦ .heights (uniqueCost (R u) (c u))) := by
  have hb := hr.castQ.addQ (oneQ E)
  have hd := hb.powQ hc.len
  refine hc.len.vector fun _ l hi ↦ ?_
  have ha := (hd.pull l).mulQ ((hc.pull l).entry hi)
  refine (ha.addQ ((hb.pull l).powQ hi)).congr fun _ ↦ ?_
  simp [uniqueCost,tilt,digits]

theorem priceMargin (hc : SP E (fun u ↦ .heights (c u))) (hr : SP E (fun u ↦ .idx (R u))) :
    SP E (fun u ↦ .rat (margin (R u) (c u))) := by
  have hv := hc.len.sumQ (x := fun u i ↦ |(c u i : ℚ)|) fun _ l hi ↦
    ((hc.pull l).entry hi).absQ
  refine ((hr.castQ.mulQ hv).addQ (oneQ E)).congr fun _ ↦ ?_
  simp [margin]

theorem chordPoint (hs : ∀ u, E.oracle u = silent)
    (hw : SP E (fun u ↦ .heights (w u))) (ht : SP E (fun u ↦ .rat (t u)))
    (hx : SP E (fun u ↦ .heights (x u))) (hy : SP E (fun u ↦ .heights (y u))) :
    ISP E (fun u ↦ .heights (blend (w u) (t u) (x u) (y u))) := by
  have ha := hw.dotZ hx
  have hb := hw.dotZ hy
  refine (hw.len.integer hs).vec fun D l hi ↦ ?_
  refine ISP.quotientZ (fun i ↦ (l.oracle i).trans (hs _)) ?_ ((hb.subZ ha).pull l)
  refine ((((hb.subQ ht).pull l).mulQ ((hx.pull l).entry hi)).addQ
    (((ht.subQ ha).pull l).mulQ ((hy.pull l).entry hi))).congr fun _ ↦ ?_
  simp [evaluate_int]

end

section
variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {t : Ω → ℤ}
  {w d : ∀ u, Vec ℤ (n u)} {a b : ∀ u, Option (Vec ℤ (n u))}
  {C : Ω → Prop} [DecidablePred C] {s r : ∀ u, Bracket (n u)}

theorem trueFlag {f : Ω → Bool} (h : SP E (fun u ↦ .bit (f u))) :
    SP E (fun u ↦ .bit (decide (f u = true))) :=
  h.congr fun u ↦ by simp

theorem stateIf (h : SP E (fun u ↦ .bit (decide (C u))))
    (hx : SP E (fun u ↦ bracket (s u))) (hy : SP E (fun u ↦ bracket (r u))) :
    SP E (fun u ↦ bracket (if C u then s u else r u)) :=
  (h.ite hx hy).congr fun _ ↦ by split <;> rfl

theorem pointIf (h : SP E (fun u ↦ .bit (decide (C u))))
    (hx : SP E (fun u ↦ point (a u))) (hy : SP E (fun u ↦ point (b u))) :
    SP E (fun u ↦ point (if C u then a u else b u)) :=
  (h.ite hx hy).congr fun _ ↦ by split <;> rfl

theorem bracketStep (hw : SP E (fun u ↦ .heights (w u))) (ht : SP E (fun u ↦ .rat (t u)))
    (hs : SP E (fun u ↦ bracket (s u))) (hd : SP E (fun u ↦ .heights (d u)))
    (ha : SP E (fun u ↦ point (a u))) :
    SP E (fun u ↦ bracket ((s u).accept (w u) (t u) (d u) (a u))) := by
  have hx := hs.fst.fst
  have hy := hs.fst.snd
  have hz := ha.snd
  have hv := hw.dotZ hz
  unfold Bracket.accept
  refine stateIf (trueFlag hs.snd.fst) ?_ hs
  refine stateIf (trueFlag ha.fst) ?_
    (hs.fst.both ((no E).both ((no E).both (no E))))
  refine stateIf ((hd.dotZ hz).ltZ (hd.dotZ hx)) ?_
    (hs.fst.both ((no E).both ((no E).both (yes E))))
  refine stateIf (hv.eqZ ht)
    ((hz.both hz).both ((no E).both ((yes E).both (no E)))) ?_
  have h := (yes E).both ((no E).both (no E))
  exact stateIf (hv.ltZ ht) ((hz.both hy).both h) ((hx.both hz).both h)

theorem bracketResult (he : ∀ u, E.oracle u = silent)
    (hw : SP E (fun u ↦ .heights (w u))) (ht : SP E (fun u ↦ .rat (t u)))
    (hs : SP E (fun u ↦ bracket (s u))) :
    ISP E (fun u ↦ point ((s u).result (w u) (t u))) := by
  refine (chordPoint he hw ht hs.fst.fst hs.fst.snd).share he fun D l hz ↦ ?_
  have hr := hs.pull l
  unfold Bracket.result
  refine Run.integer ?_ fun i ↦ (l.oracle i).trans (he _)
  refine pointIf (trueFlag hr.snd.snd.fst) ((Run.yes D).both hr.fst.fst) ?_
  exact pointIf (trueFlag hr.snd.snd.snd) ((Run.yes D).both hz)
    ((Run.no D).both hr.fst.fst.len.zeroHeights)

end

section
variable {Ω : Type*} {E : Env Ω} {n H R : Ω → ℕ} {t K : Ω → ℤ}
  {c w : ∀ u, Vec ℤ (n u)}
  {a b s : ∀ u, Option (Vec ℤ (n u))}

theorem resolveSP (hw : SP E (fun u ↦ .heights (w u))) (ht : SP E (fun u ↦ .rat (t u)))
    (ha : SP E (fun u ↦ point (a u))) (hb : SP E (fun u ↦ point (b u)))
    (hs : SP E (fun u ↦ point (s u))) :
    SP E (fun u ↦ point (resolve (w u) (t u) (a u) (b u) (s u))) := by
  have hx := hw.dotZ ha.snd
  have hy := hw.dotZ hb.snd
  have hn := (no E).both hw.len.zeroHeights
  unfold resolve
  refine pointIf ((trueFlag ha.fst).conj (trueFlag hb.fst)) ?_ hn
  refine pointIf ((ht.ltZ hx).disj (hy.ltZ ht)) hn ?_
  exact pointIf (hx.eqZ ht) ha (pointIf (hy.eqZ ht) hb hs)

end

end orderedEquations_aux_search

namespace EquationProgram.Fast

variable {Ω : Type*} {m : Ω → ℕ} {x y z : Ω → Value}

private theorem feed (h : Fast m x y)
    (k : ∀ E : Env Ω, SP E y → SP E z) : Fast m x z := h.post (k _ (Run.arg _))

private theorem feedZ (h : Fast m x y)
    (k : ∀ E : Env Ω, (∀ u, E.oracle u = silent) → SP E y → ISP E z) : Fast m x z :=
  h.comp (ofISP (k _ (fun _ ↦ rfl) (Run.arg _)))

end EquationProgram.Fast

namespace orderedEquations_aux_search

open Queries Optimization EquationProgram.Fast

section
universe v
variable {Ω : Type v} {m n H R : Ω → ℕ} {src : Ω → Value}
  {t K : Ω → ℤ} {c w x y : ∀ i, Vec ℤ (n i)}
  {o : ∀ i, Vec ℤ (n i) → Option (Vec ℤ (n i))}

/-- The input to each recursive invocation contains the same instance and
a new integer objective. The allowance for a returned point is independent
of that objective. -/
structure Reprice (m : Ω → ℕ) (src : Ω → Value)
    (o : ∀ i, Vec ℤ (n i) → Option (Vec ℤ (n i))) : Prop where
  run : ∀ {Δ : Type v} (f : Δ → Ω) (arg : Δ → Value) (d : ∀ i, Vec ℤ (n (f i))),
    Fast (m ∘ f) arg (src ∘ f) → Fast (m ∘ f) arg (fun i ↦ .heights (d i)) →
    Fast (m ∘ f) arg (fun i ↦ point (o (f i) (d i)))
  bound : ∃ B, PB m (fun i ↦ (src i).words + (src i).width) B ∧
    ∀ i d z, o i d = some z → (Value.heights z).width ≤ B i

def state {n : ℕ} (o : Vec ℤ n → Option (Vec ℤ n)) (c w : Vec ℤ n) (t : ℤ)
    (x y : Vec ℤ n) (k : ℕ) :=
  (Bracket.advance o c w t)^[k] (Bracket.start x y)

theorem Reprice.searchCode (h : Reprice m src o)
    (hc : Fast m src (fun u ↦ .heights (c u))) (hw : Fast m src (fun u ↦ .heights (w u)))
    (ht : Fast m src (fun u ↦ .rat (t u))) (hH : Fast m src (fun u ↦ .idx (H u)))
    (hx : Fast m src (fun u ↦ .heights (x u))) (hy : Fast m src (fun u ↦ .heights (y u))) :
    Fast m src (fun u ↦ point (Queries.run (o u) (search (c u) (w u) (t u) (H u) (x u) (y u)))) := by
  let s := fun u k ↦ state (o u) (c u) (w u) (t u) (x u) (y u) k
  have loop : Fast m src (fun u ↦ bracket (s u (H u))) := by
    refine hH.fold (s := fun u k ↦ bracket (s u k)) ?_ ?_ ?_ ?_
    · exact (hx.pair hy).feed fun E h ↦ h.both ((Run.yes E).both ((Run.no E).both (Run.no E)))
    · intro u j
      simp only [bracket,Value.words,Value.heights,Value.rats_words]
    · obtain ⟨B,hB,hz⟩ := h.bound
      refine ⟨_,hB.maxB (hx.width.maxB hy.width),fun u j ↦ ?_⟩
      let K := max (B u) (max (Value.heights (x u)).width (Value.heights (y u)).width)
      have hp := Bracket.retained (o u) (c u) (w u) (t u)
        (P := fun z ↦ (Value.heights z).width ≤ K)
        (fun d z he ↦ (hz u d z he).trans (le_max_left ..))
        ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)) j
      simp only [bracket,Value.width,max_self,max_eq_left (Nat.zero_le _)]
      exact max_le hp.1 hp.2
    let f := (@Sigma.fst Ω (fun u ↦ Fin (H u)))
    let a := fun i : Steps H ↦ Value.pair (src i.1) (.pair (.idx i.2.val) (bracket (s i.1 i.2.val)))
    have ha : Fast (m ∘ f) a a := arg
    have h' := ha.fst
    have hs := ha.snd.snd
    have hc' := h'.comp (hc.pull f)
    have hw' := h'.comp (hw.pull f)
    have ht' := h'.comp (ht.pull f)
    let d := fun i : Steps H ↦ secant (c i.1) (w i.1) (s i.1 i.2.val).x (s i.1 i.2.val).y
    have hd : Fast (m ∘ f) a (fun u ↦ .heights (d u)) :=
      ((hc'.pair hw').pair hs).feed fun _ h ↦ secantZ h.fst.fst h.fst.snd h.snd.fst.fst h.snd.fst.snd
    have hz := h.run f a d h' hd
    have step : Fast (m ∘ f) a (fun i ↦ bracket
        ((s i.1 i.2.val).accept (w i.1) (t i.1) (d i) (o i.1 (d i)))) :=
      (((hw'.pair ht').pair hs).pair (hd.pair hz)).feed fun _ h ↦
        bracketStep h.fst.fst.fst h.fst.fst.snd h.fst.snd h.snd.fst h.snd.snd
    exact step.congr fun _ ↦ by simp only [s,state,Function.iterate_succ_apply']; rfl
  have result : Fast m src (fun u ↦ point ((s u (H u)).result (w u) (t u))) :=
    ((hw.pair ht).pair loop).feedZ fun _ he h ↦ bracketResult he h.fst.fst h.fst.snd h.snd
  exact result.congr fun u ↦ congrArg point (Bracket.agrees ..)

theorem Reprice.imposeCode (h : Reprice m src o)
    (hc : Fast m src (fun u ↦ .heights (c u))) (hw : Fast m src (fun u ↦ .heights (w u)))
    (ht : Fast m src (fun u ↦ .rat (t u))) (hr : Fast m src (fun u ↦ .idx (R u)))
    (hH : Fast m src (fun u ↦ .idx (H u))) :
    Fast m src (fun u ↦ point (Queries.run (o u) (impose (R u) (H u) (w u) (t u) (c u)))) := by
  let d := fun u ↦ uniqueCost (R u) (c u)
  let K := fun u ↦ margin (R u) (d u)
  have hd : Fast m src (fun u ↦ .heights (d u)) :=
    (hc.pair hr).feed fun _ h ↦ uniquePrice h.fst h.snd
  have hk : Fast m src (fun u ↦ .rat (K u)) :=
    (hd.pair hr).feed fun _ h ↦ priceMargin h.fst h.snd
  let a := fun u ↦ o u (tilt 1 (K u) (d u) (w u))
  let b := fun u ↦ o u (tilt 1 (-K u) (d u) (w u))
  have ha : Fast m src (fun u ↦ point (a u)) := by
    refine h.run id src (fun u ↦ tilt 1 (K u) (d u) (w u)) arg ?_
    refine (hk.pair (hd.pair hw)).feed fun E hh ↦ tiltZ ?_ hh.fst hh.snd.fst hh.snd.snd
    exact (Run.oneQ E).congr fun _ ↦ by simp
  have hb : Fast m src (fun u ↦ point (b u)) := by
    refine h.run id src (fun u ↦ tilt 1 (-K u) (d u) (w u)) arg ?_
    refine (hk.pair (hd.pair hw)).feed fun E hh ↦ tiltZ ?_ ?_ hh.snd.fst hh.snd.snd
    · exact (Run.oneQ E).congr fun _ ↦ by simp
    exact hh.fst.negQ.congr fun _ ↦ by simp
  have hs := h.searchCode hd hw ht hH ha.snd hb.snd
  apply (((hw.pair ht).pair (ha.pair hb)).pair hs).feed
  intro E H'
  refine (resolveSP H'.fst.fst.fst H'.fst.fst.snd H'.fst.snd.fst H'.fst.snd.snd H'.snd).congr ?_
  exact fun u ↦ congrArg point (resolve_restore (o u) (d u) (w u) (t u) (K u) (H u))

end
end orderedEquations_aux_search

/-! ### Optimization in the finite box -/

namespace orderedEquations_aux_box

open orderedEquations_aux_search EquationProgram.labels
open EquationProgram.Fast EquationProgram.Bound Stages
open orderedEquations_aux_search.Optimization

structure Box (k D : ℕ) where
  I : Center.Data
  w : Fin k → OrderedRow I.n
  R : ℕ
  norm : Normalized I.sys.T w D
  finite : ∀ j, ∃ l u, I.sys.lower j = some l ∧ I.sys.upper j = some u ∧ u-l ≤ (R : ℤ)

variable {k D : ℕ}

def src (b : Box k D) := Value.pair b.I.input (.pair (.vec k fun i ↦ (b.w i).input) (.idx b.R))

def points (b : Box k D) : Set (Vec ℤ b.I.n) :=
  {x | b.I.problem.Feasible x ∧ ∀ j, (b.w j).w ⬝ᵥ x = (b.w j).num}

theorem width (b : Box k D) : Width (points b) b.R := by
  intro x hx y hy j
  obtain ⟨l,u,hl,hu,h⟩ := b.finite j
  obtain ⟨a,c⟩ := hx.1.1.2
  obtain ⟨d,e⟩ := hy.1.1.2
  have := a j _ hl
  have := c j _ hu
  have := d j _ hl
  have := e j _ hu
  rw [abs_le]; constructor <;> omega

theorem bound (b : Box k D) (x : Vec ℤ b.I.n) (hx : x ∈ points b) :
    (Value.heights x).width ≤ (src b).width := by
  have le (a z : ℤ) (h : a.natAbs ≤ z.natAbs) :
      (Value.rat a).width ≤ (Value.rat z).width := by
    simp only [Value.width,RationalTape.ratSize,Rat.num_intCast,Rat.den_intCast]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size h) _) _
  let l := b.I.sys.lower
  let u := b.I.sys.upper
  have entry (v : Vec (Option ℤ) b.I.n) (j : Fin b.I.n) (a : ℤ) (e : v j = some a) :
      (Value.rat a).width ≤ (Value.ends v).width := by
    have h := Finset.le_sup (s := Finset.univ) (f := fun i ↦ (Value.endpoint (v i)).width)
      (Finset.mem_univ j)
    rw [e] at h
    exact (le_max_right ..).trans h
  apply Finset.sup_le (s := Finset.univ)
  intro i _
  obtain ⟨a,z,ha,hz,_⟩ := b.finite i
  have := hx.1.1.2.1 i a ha
  have := hx.1.1.2.2 i z hz
  have lo := entry l i a ha
  have hi := entry u i z hz
  have hv : (Value.rat (x i)).width ≤ max (Value.ends l).width (Value.ends u).width := by
    rcases le_total (x i) 0 with h|h
    · exact (le _ a (by omega)).trans (lo.trans (le_max_left ..))
    exact (le _ z (by omega)).trans (hi.trans (le_max_right ..))
  unfold l u at hv
  simp only [src,Center.Data.input,Value.width]
  exact hv.trans (by omega)

theorem range (b : Box k D) (w : Vec ℤ b.I.n) (hw : ∀ j, (w j).natAbs ≤ D) :
    Range (points b) w (b.I.n * D * b.R) := by
  intro x hx y hy
  rw [← map_sub,evaluate_int]
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have h (i : Fin b.I.n) : |w i * (y - x) i| ≤ (D : ℤ) * b.R := by
    rw [abs_mul]
    exact mul_le_mul (by simpa using Int.ofNat_le.mpr (hw i)) (width b _ hy _ hx i)
      (abs_nonneg _) (by positivity)
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)

abbrev truncate (b : Box (k+1) D) : Box k D where
  I := ⟨b.I.p,b.I.n,extend b.I.L (b.w (Fin.last k)) (modulus D k b.I.L.m)
    (positive k b.norm.1.2.1 (b.I.L.e.symm 0).pos),b.I.sys,b.I.c⟩
  w := b.w ∘ Fin.castSucc
  R := b.R
  norm := by
    have hi := b.norm.1.2.2.2.comp (Sum.map id Fin.castSucc)
      (Sum.map_injective.mpr ⟨Function.injective_id,Fin.castSucc_injective _⟩)
    refine ⟨⟨b.norm.1.1,b.norm.1.2.1,fun i h ↦ b.norm.1.2.2.1 i (Nat.le_succ_of_le h),
      ?_⟩,fun i ↦ b.norm.2 i.castSucc⟩
    have e : (overQ (OrderedRow.H b.I.sys.T (b.w ∘ Fin.castSucc) k le_rfl)).row =
        (overQ (OrderedRow.H b.I.sys.T b.w (k+1) le_rfl)).row ∘ Sum.map id Fin.castSucc := by
      funext i
      cases i <;> rfl
    rw [← e] at hi
    exact hi
  finite := b.finite

theorem trunc_iff (b : Box (k+1) D) (x : Vec ℤ b.I.n) :
    x ∈ points (truncate b) ↔ b.I.problem.Feasible x ∧
      (∀ i : Fin k, (b.w i.castSucc).w ⬝ᵥ x = (b.w i.castSucc).num) ∧
      (b.w (Fin.last k)).w ⬝ᵥ x ≡ (b.w (Fin.last k)).num [ZMOD (modulus D k b.I.L.m : ℤ)] := by
  change ((b.I.sys.Contains x ∧ evaluate (extend b.I.L (b.w (Fin.last k))
    (modulus D k b.I.L.m) (positive k b.norm.1.2.1 (b.I.L.e.symm 0).pos)).γ x = (truncate b).I.L.r)
    ∧ _) ↔ (b.I.sys.Contains x ∧ evaluate b.I.L.γ x = b.I.L.r) ∧ _
  erw [extend_iff]
  tauto

theorem restore (b : Box (k+1) D) :
    let r := b.w (Fin.last k)
    points b = fiber (points (truncate b)) r.w r.num := by
  intro r
  ext x
  change x ∈ points b ↔ x ∈ points (truncate b) ∧ _
  rw [trunc_iff]
  exact ⟨fun ⟨hx,h⟩ ↦ ⟨⟨hx,fun i ↦ h i.castSucc,(show _ ≡ _ [ZMOD _] by rw [h])⟩,h _⟩,
    fun ⟨⟨hx,h,_⟩,he⟩ ↦ ⟨hx,fun i ↦ Fin.lastCases he h i⟩⟩

end orderedEquations_aux_box

namespace orderedEquations_aux_box
open orderedEquations_aux_search EquationProgram.labels
open EquationProgram.Fast EquationProgram.Bound Stages
open orderedEquations_aux_search.Optimization Certificates

variable {k D : ℕ}

/-- At the final index only the last congruence is left, so the previous
stage is exactly the problem with the extended label. -/
theorem sliced (b : Box (k+1) D) :
    Slice (points (truncate b)) (b.w (Fin.last k)).w (modulus D k b.I.L.m) := by
  obtain ⟨M,hm,last⟩ := lastModuli D k b.I.L.m
  have finite (j) : (b.I.sys.lower j).isSome ∧ (b.I.sys.upper j).isSome := by
    obtain ⟨l,u,hl,hu,_⟩ := b.finite j
    simp [hl,hu]
  have eq : Levels b.I b.w M (Fin.last k) = intVec ℝ '' points (truncate b) := by
    ext p
    constructor
    · rintro ⟨z,rfl,hz,h⟩
      refine ⟨z,(trunc_iff b z).mpr ⟨hz,fun j ↦ ?_,?_⟩,rfl⟩
      · simpa using h j.castSucc
      simpa [last] using h (Fin.last k)
    rintro ⟨z,hz,rfl⟩
    obtain ⟨hx,hw,he⟩ := (trunc_iff b z).mp hz
    refine ⟨z,rfl,hx,fun j ↦ ?_⟩
    cases j using Fin.lastCases with
    | last => simpa [last] using he
    | cast j => simpa using hw j
  intro t ha p hp ht
  obtain ⟨_,z,hz,rfl⟩ := convexHull_nonempty_iff.mp ⟨p,hp⟩
  have hc : t ≡ (b.w (Fin.last k)).num [ZMOD (M (Fin.last k) : ℤ)] := by
    rw [last]
    exact (Int.modEq_iff_dvd.mpr (ha z hz)).trans ((trunc_iff b z).mp hz).2.2
  have hs := interpolation b.I D b.w M finite b.norm hm (Fin.last k) t hc
  dsimp only at hs
  rw [eq] at hs
  exact hs p hp ht

theorem truncatedCode :
    Fast (fun b : Box (k+1) D ↦ b.I.L.m) src (fun b ↦ src (truncate b)) := by
  let Ω := Box (k+1) D
  let m := fun b : Ω ↦ b.I.L.m
  have h : Fast m src (@src (k+1) D) := arg
  have hm : Fast m src (fun b ↦ .idx (modulus D k (m b))) :=
    (h.fst.fst.fst.feed (fun _ t ↦ t.len)).comp (factorialCode m D k)
  have last : Fast m src (fun b ↦ (b.w (Fin.last k)).input) :=
    h.snd.fst.feed fun E t ↦ t.get (i := fun _ ↦ Fin.last k) (Run.const E k)
  have first : Fast m src (fun b ↦ .vec k fun j ↦ (b.w j.castSucc).input) :=
    h.snd.fst.feed fun E t ↦ (Run.const E k).vec fun _ l hi ↦
      (t.pull l).get (i := fun i ↦ i.2.castSucc) hi
  have hg : Fast m src (fun b ↦ (truncate b).I.L.input) :=
    ((h.fst.fst.pair last).pair hm).feedZ fun _ hs a ↦
      extendCode (L := fun b ↦ b.I.L) (e := fun b ↦ b.w (Fin.last k)) hs
        a.fst.fst a.fst.snd a.snd (fun b ↦ positive k b.norm.1.2.1 (b.I.L.e.symm 0).pos)
  exact (hg.pair h.fst.snd).pair (first.pair h.snd.snd)

theorem wholeCode {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {z : ∀ u, Vec ℤ (n u)}
    (hz : SP E (fun u ↦ .heights (z u))) :
    SP E (fun u ↦ .fractions (whole (z u))) :=
  hz.both (hz.len.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp [whole])

abbrev PricedBox (k D : ℕ) := (b : Box k D) × Vec ℤ b.I.n

def input (u : PricedBox k D) := Value.pair (src u.1) (.heights u.2)

abbrev price (u : PricedBox k D) : Center.Data :=
  ⟨u.1.I.p,u.1.I.n,u.1.I.L,u.1.I.sys,whole u.2⟩

def reply {n : ℕ} : Answer n → Option (Vec ℤ n)
  | .infeasible => none
  | .optimal x | .unbounded x _ => some x

theorem baseValid (u : PricedBox 0 D) (a : Answer u.1.I.n) (ha : (price u).problem.Correct a) :
    Optimum (points u.1) u.2 (reply a) := by
  have hp (x) : x ∈ points u.1 ↔ (price u).problem.Feasible x :=
    ⟨fun h ↦ h.1,fun h ↦ ⟨h,fun i ↦ Fin.elim0 i⟩⟩
  cases a with
  | infeasible => exact fun x hx ↦ ha x ((hp x).mp hx)
  | optimal x =>
    refine ⟨(hp x).mpr ha.1,fun y hy ↦ ?_⟩
    have le := ha.2 y ((hp y).mp hy)
    simp only [price,Center.Data.problem,whole_val,evaluate_eq_dot,intVec,dotProduct] at le
    simp only [evaluate_int,dotProduct]
    exact_mod_cast le
  | unbounded x d =>
    have hz : d = 0 := by
      funext j
      obtain ⟨l,r,hl,hr,_⟩ := u.1.finite j
      exact le_antisymm (ha.2.1.1.2.2 j r hr) (ha.2.1.1.2.1 j l hl)
    have hc := ha.2.2
    rw [hz] at hc
    simp [evaluate] at hc

theorem replyCode {Ω : Type*} {m n : Ω → ℕ} {x : Ω → Value} {a : ∀ u, Answer (n u)}
    (h : Fast m x (fun i ↦ .ipAnswer (a i))) (hn : Fast m x (fun i ↦ .idx (n i))) :
    Fast m x (fun i ↦ point (reply (a i))) := by
  let f := fun i ↦ (reply (a i)).isSome = true
  have flag : Fast m x (fun i ↦ .bit (decide (f i))) := by
    let tail := fun i ↦ match Value.ipAnswer (a i) with
      | .pair _ t => t
      | _ => .bit false
    have h' : Fast m x (fun i ↦ .pair (.bit (decide (f i))) (tail i)) :=
      h.congr fun i ↦ by unfold f tail; cases a i <;> rfl
    exact h'.fst
  refine flag.branch ?_ ?_
  · let U := {i // f i}
    let g := fun i : U ↦ (reply (a i.1)).getD 0
    let r := fun i : U ↦ match a i.1 with | .unbounded _ d => some d | _ => none
    have repr : Fast (fun i : U ↦ m i.1) (fun i ↦ x i.1) (fun i ↦
        .pair (.bit true) (.pair (.bit (r i).isSome) (if (r i).isSome then
          .pair (.heights (g i)) (.heights ((r i).getD 0)) else .heights (g i)))) := by
      refine (h.pull Subtype.val).congr fun i ↦ ?_
      have hi := i.property
      unfold f at hi
      unfold r g
      cases he : a i.val <;> simp [he,reply] at hi <;> rfl
    have hv : Fast (fun i : U ↦ m i.1) (fun i ↦ x i.1) (fun i ↦ .heights (g i)) := by
      have test := repr.snd.fst.feed fun _ h ↦ trueFlag h
      refine test.branch ?_ ?_
      · have v := repr.snd.snd.pull (@Subtype.val U fun i ↦ (r i).isSome = true)
        have w := v.congr fun i ↦ ite_eq_left i.2
        exact w.fst
      · exact (repr.snd.snd.pull Subtype.val).congr fun i ↦ ite_eq_right i.2
    exact (repr.fst.pair hv).congr fun i ↦ by unfold point; rw [show (reply (a i.1)).isSome = true from i.2]
  · refine (hn.pull Subtype.val).feed fun E h ↦ ?_
    exact ((Run.no E).both h.zeroHeights).congr fun i ↦ by
      have he : reply (a i.1) = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr i.2))
      rw [he]; rfl

end orderedEquations_aux_box

namespace orderedEquations_aux_box
open orderedEquations_aux_search EquationProgram.labels
open EquationProgram.Fast EquationProgram.Bound Stages
open orderedEquations_aux_search.Optimization Certificates

variable {k D : ℕ}

def solved (k D : ℕ) :=
  ∃ o : ∀ b : Box k D, Vec ℤ b.I.n → Option (Vec ℤ b.I.n),
    Fast (fun u : PricedBox k D ↦ u.1.I.L.m) input (fun u ↦ point (o u.1 u.2)) ∧
    ∀ b, Optimizes (points b) (o b)

theorem emptyRows (D : ℕ) : solved 0 D := by
  obtain ⟨a,ha,ok⟩ := tuCall (@price 0 D) (fun u ↦ u.1.norm.1.1)
  let m := fun u : PricedBox 0 D ↦ u.1.I.L.m
  have h : Fast m input (@input 0 D) := arg
  have hQ : Fast m input (fun u ↦ (price u).input) := by
    apply h.feed
    intro E f
    have i := f.fst.fst
    exact i.fst.both (i.snd.fst.both (i.snd.snd.fst.both (i.snd.snd.snd.fst.both
      (i.snd.snd.snd.snd.fst.both (wholeCode f.snd)))))
  exact ⟨fun b c ↦ reply (a ⟨b,c⟩),replyCode (a := a) (hQ.comp ha)
    (h.snd.feed fun _ t ↦ t.len),fun b c ↦ baseValid ⟨b,c⟩ _ (ok _)⟩

theorem advance (prev : solved k D) : solved (k+1) D := by
  obtain ⟨o,ho,ok⟩ := prev
  let Ω := PricedBox (k+1) D
  let m := fun u : Ω ↦ u.1.I.L.m
  let r := fun b : Box (k+1) D ↦ b.w (Fin.last k)
  let solver := fun b : Box (k+1) D ↦ o (truncate b)
  let H := fun b : Box (k+1) D ↦ b.I.n * D * b.R
  let ans := fun (b : Box (k+1) D) (c : Vec ℤ b.I.n) ↦
    Queries.run (solver b) (impose b.R (H b) (r b).w (r b).num c)
  refine ⟨ans,?_,?_⟩
  · have h : Fast m input (@input (k+1) D) := arg
    have sub : Reprice m input (n := fun u ↦ u.1.I.n) (fun u ↦ solver u.1) := by
      constructor
      · intro Δ f a d hs hd
        let g := fun i : Δ ↦ (⟨truncate (f i).1,d i⟩ : PricedBox k D)
        have q : Fast (m ∘ f) a (fun i ↦ input (g i)) :=
          (hs.fst.comp (truncatedCode.pull fun i ↦ (f i).1)).pair hd
        exact q.comp ((ho.pull g).reindex (computed D k))
      refine ⟨_,(h.fst.comp (truncatedCode.pull (fun u : Ω ↦ u.1))).width,fun u d z he ↦ ?_⟩
      have hz := ok (truncate u.1) d
      rw [show o (truncate u.1) d = some z from he] at hz
      exact bound _ _ hz.1
    have hr : Fast m input (fun u ↦ (r u.1).input) :=
      h.fst.snd.fst.feed fun E t ↦ t.get (i := fun _ ↦ Fin.last k) (Run.const E k)
    have hH : Fast m input (fun u ↦ .idx (H u.1)) :=
      (h.snd.pair h.fst.snd.snd).feed fun E t ↦ (t.fst.len.mul (Run.const E D)).mul t.snd
    exact sub.imposeCode h.snd hr.fst hr.snd.fst h.fst.snd.snd hH
  intro b
  rw [restore b]
  apply (sliced b).impose_correct _ (width (truncate b))
    (range (truncate b) _ (b.norm.2 (Fin.last k)).2.1) (ok _)
  exact fun x hx ↦ Int.modEq_iff_dvd.mp ((trunc_iff b x).mp hx).2.2.symm

theorem bounded (k D : ℕ) : solved k D := by
  induction k with
  | zero => exact emptyRows D
  | succ _ ih => exact advance ih

end orderedEquations_aux_box

/-! ### Equation systems and finite intervals -/

namespace orderedEquations_aux_system

open EquationProgram.Fast EquationProgram.Bound
open orderedEquations_aux_box orderedEquations_aux_search
open Certificates FiniteBox OrderedRow
open orderedEquations_aux_search.Optimization

variable {p n k D : ℕ}

structure Task (k D : ℕ) where
  I : Center.Data
  w : Fin k → OrderedRow I.n
  tu : TotallyUnimodular I.sys.T
  pos : 1 ≤ D
  bounds : PrefixBounds I.sys.T w D

abbrev src (u : Task k D) := Value.pair u.I.input (.vec k fun j ↦ (u.w j).input)

abbrev ok (u : Task k D) := OrderedRow.Correct u.I u.w

abbrev rhs (u : Task k D) : Vec ℤ k := fun i ↦ (u.w i).num
abbrev rows (u : Task k D) : Mat ℤ k u.I.n := Matrix.of fun i ↦ (u.w i).w
abbrev mat (u : Task k D) := stack u.I.sys.T (rows u)
abbrev target (u : Task k D) := Fin.append u.I.sys.b (rhs u)

def Eqns (u : Task k D) (x : Vec ℤ u.I.n) :=
  u.I.sys.T *ᵥ x = u.I.sys.b ∧ ∀ i, ((u.w i).den : ℤ) * ((u.w i).w ⬝ᵥ x) = (u.w i).num

def Zeros (u : Task k D) (x : Vec ℤ u.I.n) :=
  u.I.sys.T *ᵥ x = 0 ∧ ∀ i, (u.w i).w ⬝ᵥ x = 0

def Feas (u : Task k D) (x : Vec ℤ u.I.n) :=
  u.I.problem.Feasible x ∧ ∀ i, ((u.w i).den : ℤ) * ((u.w i).w ⬝ᵥ x) = (u.w i).num

theorem eqns_cast (u : Task k D) (x : Vec ℤ u.I.n) :
    Eqns u x ↔ PrefixSolution u.I.sys.T u.I.sys.b u.w k (intVec ℚ x) := by
  unfold Eqns PrefixSolution
  rw [funext_iff,funext_iff (f := overQ u.I.sys.T *ᵥ intVec ℚ x)]
  simp only [mulVec,overQ,map_apply,intVec,Int.coe_castRingHom,dotProduct,
    show ∀ i : Fin k, i.val < k from fun i ↦ i.isLt,forall_const]
  norm_cast

theorem zeros_sub (u : Task k D) {x y} (hx : Eqns u x) (hy : Eqns u y) :
    Zeros u (x-y) := by
  refine ⟨by rw [mulVec_sub,hx.1,hy.1,sub_self],fun j ↦ ?_⟩
  rw [dotProduct_sub,sub_eq_zero]
  have hn : ((u.w j).den : ℤ) ≠ 0 := by exact_mod_cast (u.w j).pos.ne'
  exact mul_left_cancel₀ hn ((hx.2 j).trans (hy.2 j).symm)

theorem plus (u : Task k D) {x d} (hx : Eqns u x) (hd : Zeros u d) : Eqns u (x+d) := by
  exact ⟨by rw [mulVec_add,hx.1,hd.1,add_zero],fun j ↦ by
    rw [dotProduct_add,hd.2 j,add_zero,hx.2 j]⟩

theorem feas_iff (u : Task k D) (x) :
    Feas u x ↔ Eqns u x ∧ Within u.I.sys.lower u.I.sys.upper x ∧ evaluate u.I.L.γ x = u.I.L.r := by
  unfold Feas Eqns Instance.Feasible System.Contains Center.Data.problem
  dsimp only
  tauto

theorem consistent {u : Task k D} (h : Retained u.I.sys.T u.w D) :
    ∃ x, PrefixSolution u.I.sys.T u.I.sys.b u.w k x := by
  let v := Sum.elim (intVec ℚ u.I.sys.b) (RowBound.rhs u.w).val
  obtain ⟨x,hx⟩ := h.2.2.2.mulVec_surjective v
  refine ⟨x,funext fun i ↦ congrFun hx (.inl i),fun j _ ↦ ?_⟩
  exact (RowBound.condition j x).mpr (congrFun hx (.inr j))

theorem colEq (u : Task k D) : columns (mat u)ᵀ = columns (H u.I.sys.T u.w k le_rfl)ᵀ := by
  have le (U : Submodule ℝ (Vec ℝ u.I.n)) : columns (mat u)ᵀ ≤ U ↔
      columns (H u.I.sys.T u.w k le_rfl)ᵀ ≤ U := by
    rw [RowBound.prefix_le,columns,range_mulVecLin,Submodule.span_le,Set.range_subset_iff]
    have eq (i : Fin (u.I.p+k)) : (realMat (mat u)ᵀ).col i = MinorBounds.realVec (mat u i) := rfl
    simp only [eq]
    have a (i : Fin u.I.p) : mat u (i.castAdd k) = u.I.sys.T i :=
      Fin.append_left u.I.sys.T (rows u) i
    have c (i : Fin k) : mat u (i.natAdd u.I.p) = (u.w i).w :=
      Fin.append_right u.I.sys.T (rows u) i
    simp only [Fin.forall_fin_add,a,c,
      show ∀ i : Fin k, i.val < k from fun i ↦ i.isLt,forall_const]
    rfl
  exact le_antisymm ((le _).mpr le_rfl) ((le _).mp le_rfl)

abbrev present (u : Task k D) : Presentation false :=
  ⟨u.I.p+k,u.I.n,u.I.L,u.I.sys.lower,u.I.sys.upper,u.I.c,
    fun i ↦ whole (mat u i),whole (target u)⟩

theorem row_real (v : Vec ℤ n) : ratVec ℝ (whole v).val = intVec ℝ v := by
  ext; simp [whole_val,ratVec,intVec]

theorem affine (u : Task k D) (x : Vec ℝ u.I.n) :
    (present u).affine x ↔ realMat (mat u) *ᵥ x = intVec ℝ (target u) := by
  change (∀ i, ratVec ℝ (whole (mat u i)).val ⬝ᵥ x =
    ratVec ℝ (whole (target u)).val i) ↔ _
  simp only [row_real,funext_iff]
  rfl

theorem independent (u : Task k D) (h : Retained u.I.sys.T u.w D) :
    LinearIndependent ℚ (overQ (mat u)).row := by
  have hi := (RowBound.indep_iff _).mp h.2.2.2
  rw [RowBound.indep_iff,colEq,← hi]
  simp

theorem affine_exists (u : Task k D) (h : Retained u.I.sys.T u.w D) :
    ∃ x, (present u).affine x := by
  have hi : LinearIndependent ℝ (realMat (mat u)).row :=
    (Distance.integer_independent ℚ (mat u)ᵀ).mp (independent u h)
  obtain ⟨x,hx⟩ := hi.mulVec_surjective (intVec ℝ (target u))
  exact ⟨x,(affine u x).mpr hx⟩

theorem height (u : Task k D) : μ (present u).space ≤ D := by
  have eq : (present u).space = kernel (mat u) := by
    change LinearMap.ker (Matrix.of fun i ↦ ratVec ℝ (whole (mat u i)).val).mulVecLin = _
    simp only [row_real]
    rfl
  have he : orthogonalSpace (columns (mat u)ᵀ) = MinorBounds.orth (columns (mat u)ᵀ) := by
    ext x
    rw [orthogonalSpace,Submodule.mem_iInf]
    change (∀ y : columns (mat u)ᵀ, y.val ⬝ᵥ x = 0) ↔ ∀ y ∈ columns (mat u)ᵀ, x ⬝ᵥ y = 0
    simp [Subtype.forall,dotProduct_comm x]
  have hd := (circuitEntries.1 _ (columns (mat u)ᵀ) ⟨_,_,rfl⟩).1
  rw [eq,← RowBound.orthRows,← he,← hd,colEq]
  exact u.bounds _ _

theorem real_eq (u : Task k D) (x : Vec ℤ u.I.n) :
    (present u).affine (intVec ℝ x) ↔
      u.I.sys.T *ᵥ x = u.I.sys.b ∧ ∀ i, (u.w i).w ⬝ᵥ x = (u.w i).num := by
  rw [affine,← show intVec ℝ (mat u *ᵥ x) = realMat (mat u) *ᵥ intVec ℝ x from
    MinorBounds.realVec_mulVec _ _]
  simp only [funext_iff,intVec,Int.cast_inj,Fin.forall_fin_add,mulVec,mat,stack_left,
    stack_right,target,Fin.append_left,Fin.append_right,rows,of_apply,rhs]

theorem feasible (u : Task k D) (h : Normalized u.I.sys.T u.w D) (x : Vec ℤ u.I.n) :
    (present u).feasible x ↔ Feas u x := by
  rw [feas_iff,Presentation.feasible,Presentation.relaxation,real_eq]
  have hw : RealIntervals u.I.sys.lower u.I.sys.upper (intVec ℝ x) ↔
      Within u.I.sys.lower u.I.sys.upper x := by simp [RealIntervals,Within,intVec]
  simp only [present,Eqns,fun i ↦ (h.2 i).1,Nat.cast_one,one_mul,hw,and_assoc]

theorem ray {u : Task k D} {x d : Vec ℤ u.I.n} (hx : (present u).feasible x)
    (hd : LinearReply.Improving (present u).relaxation (ratVec ℝ u.I.c.val) (intVec ℝ d)) :
    u.I.sys.Recession d ∧ (∀ j, (u.w j).w ⬝ᵥ d = 0) ∧ evaluate u.I.c.val d < 0 := by
  have he := hd.2 _ hx.1 1 one_pos.le
  rw [one_smul,show intVec ℝ x + intVec ℝ d = intVec ℝ (x+d) by ext; simp [intVec]] at he
  obtain ⟨ht,hw⟩ := (real_eq u _).mp hx.1.1
  obtain ⟨ht',hw'⟩ := (real_eq u _).mp he.1
  rw [mulVec_add,ht,add_eq_left] at ht'
  refine ⟨⟨ht',?_,?_⟩,fun j ↦ ?_,?_⟩
  · intro j a ha
    by_contra! h
    have lt : (d j : ℝ) < 0 := by exact_mod_cast h
    have hy := hx.1.2.1 j a ha
    let s := ((x j : ℝ) - a + 1) / -(d j : ℝ)
    have hs : 0 ≤ s := div_nonneg (by simp only [intVec] at hy; linarith) (by linarith)
    have hz := (hd.2 _ hx.1 s hs).2.1 j a ha
    have eq : s * -(d j : ℝ) = (x j : ℝ) - a + 1 := div_mul_cancel₀ _ (by linarith)
    simp only [intVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz
    linarith
  · intro j a ha
    by_contra! h
    have lt : 0 < (d j : ℝ) := by exact_mod_cast h
    have hy := hx.1.2.2 j a ha
    let s := ((a : ℝ) - x j + 1) / (d j : ℝ)
    have hs : 0 ≤ s := div_nonneg (by simp only [intVec] at hy; linarith) lt.le
    have hz := (hd.2 _ hx.1 s hs).2.2 j a ha
    have eq : s * (d j : ℝ) = (a : ℝ) - x j + 1 := div_mul_cancel₀ _ lt.ne'
    simp only [intVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz
    linarith
  · have e := hw' j
    rwa [dotProduct_add,hw,add_eq_left] at e
  have e := hd.1
  rw [← Distance.cast_cost] at e
  exact_mod_cast e

end orderedEquations_aux_system

namespace orderedEquations_aux_system
open EquationProgram.Fast EquationProgram.Bound
open orderedEquations_aux_box orderedEquations_aux_search
open Certificates FiniteBox OrderedRow
open orderedEquations_aux_search.Optimization

variable {p n k D : ℕ} {Ω : Type*}

def Solved (u : Ω → Task k D) :=
  ∃ a : ∀ i, Answer (u i).I.n, Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i))
    (fun i ↦ .ipAnswer (a i)) ∧ ∀ i, ok (u i) (a i)

theorem presentationCode (u : Ω → Task k D) :
    Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i)) (fun i ↦ (present (u i)).input) := by
  apply ofSP
  let E := envOf (fun i ↦ src (u i))
  have h : SP E (fun i ↦ src (u i)) := Run.arg _
  have a : SP E (fun i ↦ .integerMatrix (mat (u i))) :=
    stackProgram (C := fun i ↦ rows (u i)) h.fst.snd.fst
      (h.snd.len.vec fun _ l hi ↦ ((h.snd.pull l).get (i := fun i ↦ i.2) hi).fst)
  have b : SP E (fun i ↦ .integerVector (target (u i))) :=
    appendProgram (d := fun i ↦ rhs (u i)) h.fst.snd.snd.fst
      (h.snd.len.vec fun _ l hi ↦ ((h.snd.pull l).get (i := fun i ↦ i.2) hi).snd.fst)
  have v := h.fst.snd.snd.snd
  refine (Run.no E).both (h.fst.fst.both (v.fst.both (v.snd.fst.both
    (v.snd.snd.both (Run.both (P := fun _ _ ↦ True) ?_ (wholeCode b))))))
  exact a.len.vec fun _ l hi ↦ wholeCode ((a.pull l).get (i := fun i ↦ i.2) hi)

theorem preprocess (u : Ω → Task k D) (hD : 1 ≤ D)
    (hu : ∀ i, Normalized (u i).I.sys.T (u i).w D) :
    ∃ (a : ∀ i, LinearReply (u i).I.n) (l r : ∀ i, Vec ℤ (u i).I.n),
      Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i)) (fun i ↦ .pair (a i).encode
        (.pair (.heights (l i)) (.heights (r i)))) ∧
      ∀ i, (a i).Correct (present (u i)).relaxation (u i).I.c.val (u i).I.L.γ ∧
        (present (u i)).Preserves D ((a i).workingCost (u i).I.c.val) (l i) (r i) := by
  obtain ⟨p,d,e,hd,he,h⟩ := finiteIntervals.1 D hD
  let I := fun i ↦ present (u i)
  let m := fun i ↦ (u i).I.L.m
  obtain ⟨C,hC⟩ := uniform (fun i ↦ (u i).I.L)
    (fun i c ↦ Runs p (d (m i)) (e (m i)) (I i).size (I i).input (Preprocessed (I i) D) c)
    (fun _ _ _ h ↦ runMono h) (by
      intro G _ _
      obtain ⟨C,hC⟩ := h G
      exact ⟨C,fun i iso ↦ hC false (I i) iso (by simp)
        (affine_exists _ (hu i).1) (height _)⟩)
  have sz : PB m (fun i ↦ (I i).input.words) (fun i ↦ (I i).size) := by
    refine base.mono fun i ↦ ?_
    simp only [Presentation.input,Presentation.size,Labelling.input,Value.fixedTable,
      Value.words,Intervals.Data.fracWords]
    omega
  obtain ⟨y,hy,ok⟩ := call (C := C) (P := fun i ↦ Preprocessed (I i) D) hd he sz hC
  choose a l r ha valid using ok
  exact ⟨a,l,r,(presentationCode u).comp (hy.congr ha),valid⟩

def low (b : Option ℤ) (a : ℤ) := if b.isSome then max a (b.getD 0) else a
def high (b : Option ℤ) (a : ℤ) := if b.isSome then min a (b.getD 0) else a

abbrev restrict (u : Task k D) (h : Normalized u.I.sys.T u.w D)
    (l r : Vec ℤ u.I.n) (hw : ∀ j, r j - l j ≤ 2 * (u.I.n : ℤ) * u.I.L.m * D) :
    Box k D where
  I := ⟨u.I.p,u.I.n,u.I.L,⟨u.I.sys.T,u.I.sys.b,
    fun j ↦ some (low (u.I.sys.lower j) (l j)),
    fun j ↦ some (high (u.I.sys.upper j) (r j))⟩,u.I.c⟩
  w := u.w
  R := 2*u.I.n*u.I.L.m*D
  norm := h
  finite := by
    intro j
    refine ⟨_,_,rfl,rfl,?_⟩
    push_cast
    exact le_trans (sub_le_sub (by unfold high; split; exact min_le_left ..; exact le_rfl)
      (by unfold low; split; exact le_max_left ..; exact le_rfl)) (hw j)

theorem restricted {u : Task k D} {h : Normalized u.I.sys.T u.w D}
    {l r : Vec ℤ u.I.n} {hw : ∀ j, r j - l j ≤ 2 * (u.I.n : ℤ) * u.I.L.m * D}
    (x : Vec ℤ u.I.n) :
    x ∈ points (restrict u h l r hw) ↔ (present u).restricted l r x := by
  have lo (j) : low (u.I.sys.lower j) (l j) ≤ x j ↔
      l j ≤ x j ∧ ∀ a, u.I.sys.lower j = some a → a ≤ x j := by
    cases e : u.I.sys.lower j <;> simp [low]
  have hi (j) : x j ≤ high (u.I.sys.upper j) (r j) ↔
      x j ≤ r j ∧ ∀ a, u.I.sys.upper j = some a → x j ≤ a := by
    cases e : u.I.sys.upper j <;> simp [high]
  rw [Presentation.restricted,feasible _ h,feas_iff]
  change (((u.I.sys.T *ᵥ x = u.I.sys.b ∧ Within _ _ x) ∧ evaluate u.I.L.γ x = u.I.L.r)
    ∧ ∀ i, (u.w i).w ⬝ᵥ x = (u.w i).num) ↔ _
  simp only [restrict,Center.Data.problem,Within,Option.some.injEq,forall_eq',lo,hi,forall_and,
    Eqns,fun i ↦ (h.2 i).1,Nat.cast_one,one_mul,Pi.le_def]
  tauto

def work (c : Fractions n) (a : LinearReply n) : Vec ℤ n :=
  match a with
  | .optimal _ => clearVec c
  | _ => 0

def finish (a : LinearReply n) : Option (Vec ℤ n) → Answer n
  | none => .infeasible
  | some x => match a with
    | .unbounded _ _ d => .unbounded x d
    | _ => .optimal x

theorem clear_le (c : Fractions n) (x y : Vec ℤ n)
    (h : Stages.rowMap (clearVec c) x ≤ Stages.rowMap (clearVec c) y) :
    evaluate c.val x ≤ evaluate c.val y := by
  rw [evaluate_eq_dot,evaluate_eq_dot]
  have e (x : Vec ℤ n) : (Stages.rowMap (clearVec c) x : ℚ) =
      (factor c : ℚ) * (c.val ⬝ᵥ intVec ℚ x) := by
    rw [← smul_eq_mul,← smul_dotProduct,← cleared]
    exact (Int.castRingHom ℚ).map_dotProduct (clearVec c) x
  have hh := (Int.cast_le (R := ℚ)).mpr h
  rw [e,e] at hh
  exact le_of_mul_le_mul_left hh (posQ c)

theorem finish_ok {u : Task k D} {h : Normalized u.I.sys.T u.w D}
    {l r : Vec ℤ u.I.n} {a : LinearReply u.I.n}
    (ha : a.Correct (present u).relaxation u.I.c.val u.I.L.γ)
    (hp : (present u).Preserves D (a.workingCost u.I.c.val) l r)
    {z : Option (Vec ℤ u.I.n)}
    (hz : Optimum (points (restrict u h l r hp.1)) (work u.I.c a) z) : ok u (finish a z) := by
  cases z with
  | none =>
    intro x hx
    obtain ⟨y,hy⟩ := hp.2.1.mpr ⟨x,(feasible u h x).mpr hx⟩
    exact hz y ((restricted _).mpr hy)
  | some x =>
    have hx := (restricted _).mp hz.1
    have hf := (feasible u h x).mp hx.1
    cases a with
    | infeasible => exact (ha _ hx.1.1).elim
    | unbounded _ _ d =>
      obtain ⟨hd,hw,lt⟩ := ray hx.1 ha.2.2.2.1
      exact ⟨hf,⟨hd,ha.2.2.2.2,hw⟩,lt⟩
    | optimal _ =>
      obtain ⟨y,hy,le⟩ := hp.2.2 ⟨x,hx.1⟩
      have hxy := clear_le u.I.c x y (hz.2 _ ((restricted _).mpr hy))
      exact ⟨hf,fun z h' ↦ hxy.trans (le _ ((feasible u h z).mpr h'))⟩

end orderedEquations_aux_system

namespace orderedEquations_aux_system
open EquationProgram.Fast EquationProgram.Bound
open orderedEquations_aux_box orderedEquations_aux_search
open Certificates FiniteBox OrderedRow
open orderedEquations_aux_search.Optimization

variable {p n k D : ℕ} {Ω : Type*}

theorem clippedCode {E : Env Ω} {N : Ω → ℕ} {l r : ∀ u, Vec ℤ (N u)}
    {a b : ∀ u, Vec (Option ℤ) (N u)}
    (ha : SP E (fun i ↦ .ends (a i))) (hb : SP E (fun i ↦ .ends (b i)))
    (hl : SP E (fun i ↦ .heights (l i))) (hr : SP E (fun i ↦ .heights (r i))) :
    SP E (fun i ↦ .ends fun j ↦ some (low (a i j) (l i j))) ∧
    SP E (fun i ↦ .ends fun j ↦ some (high (b i j) (r i j))) := by
  constructor
  · refine hl.len.vec fun F t hj ↦ (Run.yes F).both (Q := fun _ _ ↦ True) ?_
    have hx := (ha.pull t).get (i := fun i ↦ i.2) hj
    have hy := (hl.pull t).entry hj
    exact ((trueFlag hx.fst).ite (hy.maxQ hx.snd) hy).congr fun i ↦ by
      cases he : a i.1 i.2 <;> simp [he,low]
  refine hr.len.vec fun F t hj ↦ (Run.yes F).both (Q := fun _ _ ↦ True) ?_
  have hx := (hb.pull t).get (i := fun i ↦ i.2) hj
  have hy := (hr.pull t).entry hj
  exact ((trueFlag hx.fst).ite (hy.minQ hx.snd) hy).congr fun i ↦ by
    cases he : b i.1 i.2 <;> simp [he,high]

def tag : LinearReply n → ℕ
  | .infeasible => 0
  | .optimal _ => 1
  | .unbounded .. => 2

def payload : LinearReply n → Value
  | .infeasible => .bit false
  | .optimal x => .fractions x
  | .unbounded x r d => .pair (.fractions x) (.pair (.fractions r) (.integerVector d))

theorem status {E : Env Ω} {N : Ω → ℕ} {a : ∀ u, LinearReply (N u)}
    (h : SP E (fun i ↦ (a i).encode)) :
    SP E (fun i ↦ .pair (.idx (tag (a i))) (payload (a i))) :=
  h.congr fun i ↦ by cases a i <;> rfl

theorem workCode {E : Env Ω} {N : Ω → ℕ} {a : ∀ u, LinearReply (N u)}
    {c : ∀ u, Fractions (N u)}
    (ha : SP E (fun i ↦ (a i).encode)) (hc : SP E (fun i ↦ .fractions (c i))) :
    SP E (fun i ↦ .heights (work (c i) (a i))) :=
  (((status ha).fst.eq (Run.one E)).ite (clearProgram hc) hc.fst.len.zeroHeights).congr
    fun i ↦ by cases a i <;> rfl

theorem finishCode {E : Env Ω} {N : Ω → ℕ} {a : ∀ u, LinearReply (N u)}
    {z : ∀ u, Option (Vec ℤ (N u))}
    (ha : SP E (fun i ↦ (a i).encode)) (hz : SP E (fun i ↦ point (z i))) :
    SP E (fun i ↦ .ipAnswer (finish (a i) (z i))) := by
  let flag := fun i ↦ tag (a i) = 2
  have test := (status ha).fst.eq (Run.const E 2)
  refine test.branchOn ?_ ?_
  · intro F l
    let d := fun i : {i // flag i} ↦ match a i.1 with
      | .unbounded _ _ d => d
      | _ => (0 : Vec ℤ (N i.1))
    let head := fun i : {i // flag i} ↦ match a i.1 with
      | .unbounded x r _ => (Value.fractions x,Value.fractions r)
      | _ => (.bit false,.bit false)
    have hd : SP F (fun i ↦ .pair (head i).1 (.pair (head i).2 (.heights (d i)))) := by
      refine ((status ha).snd.pull l).congr fun i ↦ ?_
      have hi := i.property
      unfold head d
      cases e : a i.val <;> simp [e,tag] at hi
      rfl
    have hx := hz.pull l
    have hv := (Run.yes F).both ((Run.yes F).both (hx.snd.both hd.snd.snd))
    refine ((trueFlag hx.fst).ite hv ((Run.no F).both (Run.no F))).congr fun i ↦ ?_
    have hi := i.property
    unfold d
    cases e : a i.val <;> simp [e,tag] at hi
    cases z i.val <;> rfl
  intro F l
  have hx := hz.pull l
  have hv := (Run.yes F).both ((Run.no F).both hx.snd)
  refine ((trueFlag hx.fst).ite hv ((Run.no F).both (Run.no F))).congr fun i ↦ ?_
  have hi := i.property
  cases e : a i.val <;> simp [e,tag] at hi <;> cases z i.val <;> rfl

theorem normalized (u : Ω → Task k D) (hD : 1 ≤ D)
    (hu : ∀ i, Normalized (u i).I.sys.T (u i).w D) : Solved u := by
  obtain ⟨a,l,r,ha,hp⟩ := preprocess u hD hu
  obtain ⟨o,ho,hopt⟩ := bounded k D
  let b := fun i ↦ restrict (u i) (hu i) (l i) (r i) (hp i).2.1
  let c := fun i ↦ work (u i).I.c (a i)
  let j := fun i ↦ (⟨b i,c i⟩ : PricedBox k D)
  let z := fun i ↦ o (b i) (c i)
  let m := fun i ↦ (u i).I.L.m
  let x := fun i ↦ src (u i)
  have hq : Fast m x (fun i ↦ input (j i)) := by
    apply ((arg : Fast m x x).pair ha).feed
    intro E data
    have h := data.fst.fst
    have v := h.snd.snd.snd
    have prep := data.snd
    have ⟨h₁,h₂⟩ := clippedCode (l := l) (r := r)
      (a := fun i ↦ (u i).I.sys.lower) (b := fun i ↦ (u i).I.sys.upper)
      v.fst v.snd.fst prep.snd.fst prep.snd.snd
    have sys := h.fst.both (h.snd.fst.both (h.snd.snd.fst.both
      (h₁.both (h₂.both v.snd.snd))))
    have R := (((Run.const E 2).mul v.fst.len).mul h.fst.fst.len).mul (Run.const E D)
    exact (sys.both (data.fst.snd.both R)).both (workCode prep.fst v.snd.snd)
  have hz : Fast m x (fun i ↦ point (z i)) := hq.comp (ho.pull j)
  exact ⟨fun i ↦ finish (a i) (z i),(ha.fst.pair hz).feed fun _ h ↦ finishCode h.fst h.snd,
    fun i ↦ finish_ok (h := hu i) (hp i).1 (hp i).2 (hopt _ _)⟩

end orderedEquations_aux_system

namespace orderedEquations_aux_system
open EquationProgram.Fast EquationProgram.Bound
open orderedEquations_aux_box Certificates OrderedRow

variable {p n k D : ℕ} {Ω : Type*}

theorem split (u : Ω → Task k D) {P : Ω → Prop} [DecidablePred P]
    (h : Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i)) (fun i ↦ .bit (decide (P i))))
    (yes : Solved (fun i : {i // P i} ↦ u i.1))
    (no : Solved (fun i : {i // ¬ P i} ↦ u i.1)) : Solved u := by
  obtain ⟨a,ha,h₁⟩ := yes
  obtain ⟨b,hb,h₂⟩ := no
  let c : ∀ i, Answer (u i).I.n := fun i ↦ if t : P i then a ⟨i,t⟩ else b ⟨i,t⟩
  refine ⟨c,h.branch ?_ ?_,fun i ↦ ?_⟩
  · exact ha.congr fun i ↦ by simp [c,i.2]
  · exact hb.congr fun i ↦ by simp [c,i.2]
  unfold c
  split
  · exact h₁ ⟨i,‹_›⟩
  exact h₂ ⟨i,‹_›⟩

theorem reject (u : Ω → Task k D) (h : ∀ i x, ¬Eqns (u i) x) : Solved u := by
  refine ⟨fun _ ↦ .infeasible,ofSP ((Run.no _).both (Run.no _)),fun i x hx ↦ ?_⟩
  exact h i x ((feas_iff _ _).mp hx).1

theorem transfer {j q : ℕ} (u : Task k D) (T : Mat ℤ q u.I.n) (b : Vec ℤ q)
    (w : Fin j → OrderedRow u.I.n) (ht : TotallyUnimodular T) (hp : PrefixBounds T w D)
    (a : Answer u.I.n) :
    let v : Task j D := ⟨⟨q,u.I.n,u.I.L,⟨T,b,u.I.sys.lower,u.I.sys.upper⟩,u.I.c⟩,w,ht,u.pos,hp⟩
    (∀ x, Eqns u x ↔ Eqns v x) → ok v a → ok u a := by
  intro v he ha
  have hf (x) : Feas u x ↔ Feas v x := by rw [feas_iff,feas_iff,he]
  cases a with
  | infeasible => exact fun x hx ↦ ha x ((hf x).mp hx)
  | optimal x => exact ⟨(hf x).mpr ha.1,fun y hy ↦ ha.2 y ((hf y).mp hy)⟩
  | unbounded x d =>
    have hx := (feas_iff v x).mp ha.1
    have hd : Zeros v d := ⟨ha.2.1.1.1,ha.2.1.2.2⟩
    have hz := zeros_sub u ((he _).mpr (plus v hx.1 hd)) ((he _).mpr hx.1)
    rw [add_sub_cancel_left] at hz
    exact ⟨(hf x).mpr ha.1,⟨⟨hz.1,ha.2.1.1.2⟩,ha.2.1.2.1,hz.2⟩,ha.2.2⟩

def accepted (u : Task k D) (v : Value) :=
  ∃ w : Fin k → OrderedRow u.I.n, v = withResult (.vec k fun j ↦ (w j).input) ∧
    Normalized u.I.sys.T w D ∧
    ∀ x, PrefixSolution u.I.sys.T u.I.sys.b u.w k x ↔ PrefixSolution u.I.sys.T u.I.sys.b w k x

def normalReply (u : Task k D) (v : Value) :=
  (v = noResult ∧ ∀ x, ¬Eqns u x) ∨ accepted u v

theorem normalCall (u : Ω → Task k D) (hu : ∀ i, Retained (u i).I.sys.T (u i).w D) :
    ∃ y, Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i)) y ∧ ∀ i, normalReply (u i) (y i) := by
  obtain ⟨q,d,e,h⟩ := rowNormalization k D
  let m := fun i ↦ (u i).I.L.m
  let a := fun i ↦ RowBound.data (u i).I.sys.T (u i).I.sys.b (u i).w
  let N := fun i ↦ (u i).I.p + (u i).I.n + k
  have prep : Fast m (fun i ↦ src (u i)) a := by
    apply ofSP
    have f : SP (envOf (fun i ↦ src (u i))) (fun i ↦ src (u i)) := Run.arg _
    exact (f.fst.snd.snd.snd.fst.len.both f.fst.snd.fst).both (f.fst.snd.snd.fst.both f.snd)
  have sz : PB m (fun i ↦ (a i).words) N := by
    refine base.mono fun i ↦ ?_
    simp only [a,N,RowBound.data,Value.words,Value.integerMatrix]
    omega
  have run (i) : Runs q d e (N i) (a i) (normalReply (u i)) := by
    obtain ⟨t,y,ht,hc,h₁,h₂,ok⟩ :=
      h _ _ _ _ _ (hu i) (consistent (u := u i) (hu i))
    refine ⟨t,y,ht,hc,h₁,h₂,?_⟩
    rcases ok with ⟨e,hn,_⟩|⟨w,e,_,hv,he⟩
    · exact .inl ⟨e,fun x hx ↦ hn _ ((eqns_cast _ x).mp hx)⟩
    exact .inr ⟨w,e,hv,(he k le_rfl).2⟩
  obtain ⟨y,hy,hv⟩ := call (C := fun _ ↦ 1) (P := fun i ↦ normalReply (u i))
    (.const d) (.const e) sz run
  exact ⟨y,prep.comp hy,hv⟩

theorem retained (u : Ω → Task k D) (hD : 1 ≤ D)
    (hu : ∀ i, Retained (u i).I.sys.T (u i).w D) : Solved u := by
  obtain ⟨y,hy,hv⟩ := normalCall u hu
  let P := fun i ↦ accepted (u i) (y i)
  have hf : Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i))
      (fun i ↦ .bit (decide (P i))) := by
    let tail := fun i ↦ match y i with | .pair _ v => v | _ => .bit false
    suffices Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i))
        (fun i ↦ .pair (.bit (decide (P i))) (tail i)) from this.fst
    refine hy.congr fun i ↦ ?_
    by_cases hi : P i
    · rw [decide_eq_true hi]
      obtain ⟨w,e,_⟩ := hi
      unfold tail
      rw [e]; rfl
    rw [decide_eq_false hi]
    have e := ((hv i).resolve_right hi).1
    unfold tail
    rw [e]; rfl
  refine split u hf ?_ (reject _ fun i ↦ ((hv i.1).resolve_right i.2).2)
  let U := {i // P i}
  choose w he hw eq using fun i : U ↦ (show accepted (u i.1) (y i.1) from i.2)
  let v := fun i : U ↦ (⟨(u i.1).I,w i,(u i.1).tu,hD,(hw i).1.2.2.1⟩ : Task k D)
  obtain ⟨a,ha,ok⟩ := normalized v hD hw
  have wi := (hy.pull (@Subtype.val Ω P)).congr he
  refine ⟨a,((arg.fst).pair wi.snd).comp ha,fun i ↦ ?_⟩
  have heq (x) : Eqns (u i.1) x ↔ Eqns (v i) x := by
    rw [eqns_cast,eqns_cast]
    exact eq i _
  exact transfer (u i.1) _ _ (w i) (u i.1).tu (v i).bounds _ heq (ok i)

end orderedEquations_aux_system

/-! ### Consistency and selection of independent equations -/

namespace orderedEquations_aux_system
open EquationProgram.Fast EquationProgram.Bound Certificates OrderedRow

variable {p n k D j q : ℕ} {Ω : Type*}

def Cons (u : Task k D) := ∃ x, PrefixSolution u.I.sys.T u.I.sys.b u.w k x

abbrev targetQ (u : Task k D) :=
  Fin.append (intVec ℚ u.I.sys.b) (RowBound.rhs u.w).val

theorem sol (u : Task k D) (x : Vec ℚ u.I.n) :
    PrefixSolution u.I.sys.T u.I.sys.b u.w k x ↔ overQ (mat u) *ᵥ x = targetQ u := by
  simp only [PrefixSolution,funext_iff,Fin.forall_fin_add,targetQ,Fin.append_left,Fin.append_right,
    show ∀ i : Fin k, i.val < k from fun i ↦ i.isLt,forall_const,RowBound.condition,
    mulVec,mat,overQ,Matrix.map_apply,stack_left,stack_right,rows,of_apply]
  rfl

def aug (A : Mat ℚ p n) (b : Vec ℚ p) : Mat ℚ p (n+1) :=
  Matrix.of fun i ↦ Fin.cons (b i) (A i)

theorem aug_rank (A : Mat ℚ p n) (b : Vec ℚ p) :
    A.rank = (aug A b).rank ↔ ∃ x, A *ᵥ x = b := by
  let B := aug A b
  let U := LinearMap.range A.mulVecLin
  let V := LinearMap.range B.mulVecLin
  have h₀ : B.col 0 = b := by ext i; simp [Matrix.col,B,aug]
  have hs (i : Fin n) : B.col i.succ = A.col i := by ext j; simp [Matrix.col,B,aug]
  have incl : U ≤ V := by
    unfold U V
    rw [range_mulVecLin,range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,hs i⟩
  change Module.finrank ℚ U = Module.finrank ℚ V ↔ b ∈ U
  constructor
  · intro h
    rw [Submodule.eq_of_le_of_finrank_eq incl h, show V = _ from B.range_mulVecLin]
    exact Submodule.subset_span ⟨_,h₀⟩
  intro h
  suffices U = V by rw [this]
  apply le_antisymm incl
  unfold V
  rw [range_mulVecLin,Submodule.span_le,Set.range_subset_iff]
  intro i
  cases i using Fin.cases with
  | zero => rw [h₀]; exact h
  | succ i =>
    rw [hs, show U = _ from A.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self i)

theorem consProgram (u : Ω → Task k D) :
    Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i)) (fun i ↦ .bit (decide (Cons (u i)))) := by
  apply ofSP
  let E := envOf (fun i ↦ src (u i))
  have h : SP E (fun i ↦ src (u i)) := Run.arg _
  have ha : SP E (fun i ↦ .mat (overQ (mat (u i)))) :=
    stackProgram (C := fun i ↦ rows (u i)) h.fst.snd.fst
      (h.snd.len.vec fun _ l hi ↦ ((h.snd.pull l).get (i := fun i ↦ i.2) hi).fst)
  have hd : SP E (fun i ↦ RowBound.data (u i).I.sys.T (u i).I.sys.b (u i).w) :=
    (h.fst.snd.snd.snd.fst.len.both h.fst.snd.fst).both (h.fst.snd.snd.fst.both h.snd)
  have hb : SP E (fun i ↦ .rats (targetQ (u i))) :=
    Run.concat (U := fun _ ↦ ℚ) (encode := fun _ ↦ Value.rat)
      (x := fun i ↦ intVec ℚ (u i).I.sys.b) (y := fun i ↦ (RowBound.rhs (u i).w).val)
      hd.snd.fst (RowBound.denominators hd).fractionValues
  have hc : SP E (fun i ↦ .mat (aug (overQ (mat (u i))) (targetQ (u i)))) :=
    ha.len.vec fun _ l hi ↦ ((hb.pull l).entry hi).consQ ((ha.pull l).line hi)
  exact (ha.matrixRank.eq hc.matrixRank).iff fun i ↦
    (aug_rank _ _).trans (exists_congr fun x ↦ (sol (u i) x).symm)

theorem row_rank {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℤ) :
    Module.finrank ℝ (columns Mᵀ) = (overQ M).rank := by
  rw [Distance.columns_rank]
  exact rank_transpose (overQ M)

theorem same {A : Mat ℚ p n} {B : Mat ℚ q n} {b : Vec ℚ p} {c : Vec ℚ q}
    (hr : A.rank = B.rank) (hs : ∃ x, A *ᵥ x = b)
    (hi : ∀ x, A *ᵥ x = b → B *ᵥ x = c) (x : Vec ℚ n) :
    A *ᵥ x = b ↔ B *ᵥ x = c := by
  obtain ⟨z,hz⟩ := hs
  have hw := hi z hz
  have sub : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    intro d hd
    change A *ᵥ d = 0 at hd
    have h := hi (z+d) (by rw [mulVec_add,hz,hd,add_zero])
    rw [mulVec_add,hw] at h
    exact add_left_cancel (h.trans (add_zero c).symm)
  have hk := Submodule.eq_of_le_of_finrank_eq sub (by
    have h₁ := A.mulVecLin.finrank_range_add_finrank_ker
    have h₂ := B.mulVecLin.finrank_range_add_finrank_ker
    unfold Matrix.rank at hr
    omega)
  have he : (x-z) ∈ LinearMap.ker A.mulVecLin ↔ (x-z) ∈ LinearMap.ker B.mulVecLin := by rw [hk]
  change A *ᵥ (x-z) = 0 ↔ B *ᵥ (x-z) = 0 at he
  rwa [mulVec_sub,mulVec_sub,hz,hw,sub_eq_zero,sub_eq_zero] at he

theorem equivalent (u : Task k D) (T : Mat ℤ q u.I.n) (b : Vec ℤ q)
    (w : Fin j → OrderedRow u.I.n) (ht : TotallyUnimodular T) (hp : PrefixBounds T w D)
    (h : Cons u)
    (hr : columns (H u.I.sys.T u.w k le_rfl)ᵀ = columns (H T w j le_rfl)ᵀ)
    (hi : ∀ x, PrefixSolution u.I.sys.T u.I.sys.b u.w k x → PrefixSolution T b w j x) :
    let v : Task j D := ⟨⟨q,u.I.n,u.I.L,⟨T,b,u.I.sys.lower,u.I.sys.upper⟩,u.I.c⟩,w,ht,u.pos,hp⟩
    ∀ x, Eqns u x ↔ Eqns v x := by
  intro v x
  rw [eqns_cast,eqns_cast,sol,sol]
  have e : columns (mat u)ᵀ = columns (mat v)ᵀ := by rw [colEq,colEq]; exact hr
  apply same (by rw [← row_rank,← row_rank,e])
  · exact h.imp fun _ hx ↦ (sol u _).mp hx
  exact fun z hz ↦ (sol v _).mp (hi z ((sol u _).mpr hz))

end orderedEquations_aux_system

namespace orderedEquations_aux_system
open EquationProgram.Fast EquationProgram.Bound Certificates OrderedRow

variable {p n k D j q : ℕ} {Ω : Type*}

theorem rows_le (T : Mat ℤ p n) (U : Submodule ℝ (Vec ℝ n)) :
    columns Tᵀ ≤ U ↔ ∀ i, MinorBounds.realVec (T i) ∈ U := by
  rw [columns,range_mulVecLin,Submodule.span_le,Set.range_subset_iff]
  rfl

theorem lift_rows {T : Mat ℤ p n} {S : Mat ℤ q n} (w : Fin k → OrderedRow n)
    (e : columns Tᵀ = columns Sᵀ) (l : ℕ) (hl : l ≤ k) :
    columns (H T w l hl)ᵀ = columns (H S w l hl)ᵀ := by
  have le (U : Submodule ℝ (Vec ℝ n)) :
      columns (H T w l hl)ᵀ ≤ U ↔ columns (H S w l hl)ᵀ ≤ U := by
    rw [RowBound.prefix_le,RowBound.prefix_le,← rows_le,← rows_le,e]
  exact le_antisymm ((le _).mpr le_rfl) ((le _).mp le_rfl)

abbrev pick (T : Mat ℤ p n) := Greedy.order (overQ T) ∅ rfl
abbrev reduced (T : Mat ℤ p n) := T.submatrix (pick T) id

theorem pick_li (T : Mat ℤ p n) : LinearIndependent ℚ (overQ (reduced T)).row :=
  (Greedy.order_spec (overQ T) ∅ rfl).2

theorem pick_space (T : Mat ℤ p n) : columns Tᵀ = columns (reduced T)ᵀ := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [rows_le]
    exact fun i ↦ (rows_le T _).mp le_rfl (pick T i)
  rw [← (RowBound.indep_iff _).mp (pick_li T),Fintype.card_fin,row_rank]

abbrev basis (u : Task k D) : Task k D :=
  ⟨⟨(overQ u.I.sys.T).rank,u.I.n,u.I.L,
    ⟨reduced u.I.sys.T,u.I.sys.b ∘ pick u.I.sys.T,u.I.sys.lower,u.I.sys.upper⟩,u.I.c⟩,
    u.w,u.tu.submatrix _ _,u.pos,fun l hl ↦ by
      rw [← lift_rows u.w (pick_space u.I.sys.T)]; exact u.bounds l hl⟩

theorem basis_imp (u : Task k D) (x) (hx : PrefixSolution u.I.sys.T u.I.sys.b u.w k x) :
    PrefixSolution (basis u).I.sys.T (basis u).I.sys.b (basis u).w k x :=
  ⟨funext fun i ↦ congrFun hx.1 (pick u.I.sys.T i),hx.2⟩

theorem basis_solve (u : Ω → Task k D) (h : ∀ i, Cons (u i))
    (hs : Solved (fun i ↦ basis (u i))) : Solved u := by
  obtain ⟨a,ha,ho⟩ := hs
  have prep : Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i)) (fun i ↦ src (basis (u i))) := by
    apply ofSP
    let E := envOf (fun i ↦ src (u i))
    have f : SP E (fun i ↦ src (u i)) := Run.arg _
    have M : SP E (fun i ↦ .mat (overQ (u i).I.sys.T)) := f.fst.snd.fst
    have hr := M.greedyOrder M.len.empty (r := fun i ↦ (overQ (u i).I.sys.T).rank) fun _ ↦ rfl
    have ht := M.pickRows (R := fun i ↦ pick (u i).I.sys.T) hr
    have hb := Run.selectedHeights (I := fun i ↦ pick (u i).I.sys.T)
      (x := fun i ↦ (u i).I.sys.b) f.fst.snd.snd.fst hr
    exact (f.fst.fst.both (ht.both (hb.both f.fst.snd.snd.snd))).both f.snd
  refine ⟨a,prep.comp ha,fun i ↦ ?_⟩
  have he := equivalent (u i) _ _ _ (basis (u i)).tu (basis (u i)).bounds (h i)
    (lift_rows (u i).w (pick_space _) _ _) (basis_imp _)
  exact transfer (u i) _ _ _ (basis (u i)).tu (basis (u i)).bounds _ he (ho i)

abbrev space (u : Task k D) (j : ℕ) (hj : j ≤ k) := columns (H u.I.sys.T u.w j hj)ᵀ

def Good (u : Task k D) (j : ℕ) (hj : j ≤ k) :=
  u.I.p + j = Module.finrank ℝ (space u j hj)

theorem good_iff (u : Task k D) (hj : j ≤ k) :
    Good u j hj ↔ LinearIndependent ℚ (overQ (H u.I.sys.T u.w j hj)).row := by
  rw [RowBound.indep_iff,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  rfl

theorem start (u : Task k D) (h : LinearIndependent ℚ (overQ u.I.sys.T).row) :
    Good u 0 (Nat.zero_le _) := by
  have e : space u 0 (Nat.zero_le _) = columns u.I.sys.Tᵀ := by
    apply le_antisymm
    · rw [space,RowBound.prefix_le,← rows_le]
      exact ⟨le_rfl,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    rw [rows_le]
    exact ((RowBound.prefix_le 0 (Nat.zero_le k) (T := u.I.sys.T) (w := u.w)).mp le_rfl).1
  unfold Good
  rw [e,← (RowBound.indep_iff _).mp h,Fintype.card_fin,add_zero]

abbrev cut (u : Task k D) (j : ℕ) (hj : j ≤ k) : Task j D :=
  ⟨u.I,fun i ↦ u.w (i.castLE hj),u.tu,u.pos,fun l hl ↦ u.bounds l (hl.trans hj)⟩

theorem goodCode (u : Ω → Task k D) (hj : j ≤ k) :
    Fast (fun i ↦ (u i).I.L.m) (fun i ↦ src (u i))
      (fun i ↦ .bit (decide (Good (u i) j hj))) := by
  apply ofSP
  let E := envOf (fun i ↦ src (u i))
  have f : SP E (fun i ↦ src (u i)) := Run.arg _
  let v := fun i ↦ cut (u i) j hj
  have M : SP E (fun i ↦ .mat (overQ (mat (v i)))) :=
    stackProgram (C := fun i ↦ rows (v i)) f.fst.snd.fst
      ((Run.const E j).vec fun _ l hi ↦ ((f.snd.pull l).get (i := fun i ↦ i.2.castLE hj) hi).fst)
  refine (M.len.eq M.matrixRank).iff fun i ↦ ?_
  rw [← row_rank,colEq]
  rfl

theorem redundant (u : Task k D) (i : Fin k) (h : Good u i.val i.isLt.le)
    (h' : ¬ Good u (i.val+1) i.isLt) :
    MinorBounds.realVec (u.w i).w ∈ space u i.val i.isLt.le := by
  let U := space u i.val i.isLt.le
  let V := space u (i.val+1) i.isLt
  have spec := (RowBound.next_le (T := u.I.sys.T) (w := u.w) (U := V) i).mp le_rfl
  rw [RowBound.frame_eq] at spec
  have hle : U ≤ V := spec.1
  have dim : Module.finrank ℝ V ≤ u.I.p + (i.val+1) := by
    unfold V space
    rw [row_rank]
    simpa only [Fintype.card_sum,Fintype.card_fin] using
      Matrix.rank_le_card_height (overQ (H u.I.sys.T u.w (i.val+1) i.isLt))
  have e : U = V := by
    apply Submodule.eq_of_le_of_finrank_le hle
    change u.I.p + i.val = Module.finrank ℝ U at h
    change ¬u.I.p + (i.val+1) = Module.finrank ℝ V at h'
    omega
  change MinorBounds.realVec (u.w i).w ∈ U
  rw [e]
  exact spec.2

end orderedEquations_aux_system

namespace orderedEquations_aux_system
open EquationProgram.Fast EquationProgram.Bound Certificates OrderedRow

variable {k D : ℕ}

def before (i : Fin (k+1)) (j : ℕ) := if i.val ≤ j then j+1 else j

theorem before_le (i : Fin (k+1)) (j : ℕ) (hj : j ≤ k) : before i j ≤ k + 1 := by
  unfold before; split <;> omega

theorem skip_val (i : Fin (k+1)) (r : Fin k) :
    (i.succAbove r).val = if r.val < i.val then r.val else r.val+1 := by
  simp [Fin.succAbove,Fin.lt_def,apply_ite Fin.val]

theorem skip_space (u : Task (k+1) D) (i : Fin (k+1))
    (h : MinorBounds.realVec (u.w i).w ∈ space u i.val i.isLt.le) (j : ℕ) (hj : j ≤ k) :
    columns (H u.I.sys.T (u.w ∘ i.succAbove) j hj)ᵀ =
      space u (before i j) (before_le i j hj) := by
  have le (U : Submodule ℝ (Vec ℝ u.I.n)) :
      columns (H u.I.sys.T (u.w ∘ i.succAbove) j hj)ᵀ ≤ U ↔
        space u (before i j) (before_le i j hj) ≤ U := by
    rw [space,RowBound.prefix_le,RowBound.prefix_le]
    constructor
    · rintro ⟨ht,hw⟩
      refine ⟨ht,fun l hl ↦ ?_⟩
      by_cases e : l = i
      · subst l
        have hle : space u i.val i.isLt.le ≤ U := by
          rw [space,RowBound.prefix_le]
          refine ⟨ht,fun r hr ↦ ?_⟩
          obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq (show r ≠ i by omega)
          apply hw r
          rw [skip_val] at hr
          unfold before at hl
          split_ifs at * <;> omega
        exact hle h
      obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq e
      apply hw r
      rw [skip_val] at hl
      unfold before at hl
      split_ifs at hl <;> omega
    rintro ⟨ht,hw⟩
    refine ⟨ht,fun r hr ↦ hw _ ?_⟩
    rw [skip_val]
    unfold before
    split_ifs <;> omega
  exact le_antisymm ((le _).mpr le_rfl) ((le _).mp le_rfl)

abbrev skip (u : Task (k+1) D) (i : Fin (k+1))
    (h : MinorBounds.realVec (u.w i).w ∈ space u i.val i.isLt.le) : Task k D :=
  ⟨u.I,u.w ∘ i.succAbove,u.tu,u.pos,fun j hj ↦ by
    rw [skip_space u i h j hj]; exact u.bounds _ _⟩

theorem skip_imp (u : Task (k+1) D) (i : Fin (k+1)) (x)
    (h : PrefixSolution u.I.sys.T u.I.sys.b u.w (k+1) x) :
    PrefixSolution u.I.sys.T u.I.sys.b (u.w ∘ i.succAbove) k x :=
  ⟨h.1,fun r _ ↦ h.2 _ (i.succAbove r).isLt⟩

def Ready (k D : ℕ) : Prop :=
  ∀ {Ω : Type 1} (u : Ω → Task k D), (∀ i, Cons (u i)) →
    (∀ i, LinearIndependent ℚ (overQ (u i).I.sys.T).row) → Solved u

theorem remove {Ω : Type 1} (prev : Ready k D) (u : Ω → Task (k+1) D)
    (hc : ∀ a, Cons (u a)) (ht : ∀ a, LinearIndependent ℚ (overQ (u a).I.sys.T).row)
    (i : Fin (k+1)) (h : ∀ a, MinorBounds.realVec ((u a).w i).w ∈ space (u a) i.val i.isLt.le) :
    Solved u := by
  let v := fun a ↦ skip (u a) i (h a)
  obtain ⟨b,hb,ho⟩ := prev v (fun a ↦ (hc a).imp (skip_imp _ i)) ht
  have prep : Fast (fun a ↦ (u a).I.L.m) (fun a ↦ src (u a)) (fun a ↦ src (v a)) := by
    apply ofSP
    let E := envOf (fun a ↦ src (u a))
    have f : SP E (fun a ↦ src (u a)) := Run.arg _
    refine f.fst.both ((Run.const E k).vec fun F l hr ↦ ?_)
    refine (f.snd.pull l).get (Q := fun _ _ ↦ True) (i := fun r ↦ i.succAbove r.2) ?_
    refine ((hr.lt (Run.const F i.val)).ite hr (hr.add (Run.one F))).congr fun r ↦ ?_
    rw [skip_val,apply_ite Value.idx]
  refine ⟨b,prep.comp hb,fun a ↦ ?_⟩
  have eq : space (u a) (k+1) le_rfl = space (v a) k le_rfl := by
    have he := skip_space (u a) i (h a) k le_rfl
    have el : before i k = k+1 := ite_eq_left (Nat.le_of_lt_succ i.isLt)
    simp only [el] at he
    exact he.symm
  have he := equivalent (u a) _ _ _ (v a).tu (v a).bounds (hc a) eq (skip_imp _ i)
  exact transfer (u a) _ _ _ (v a).tu (v a).bounds _ he (ho a)

/-- Scan the prefixes in order. A failed rank test permits deletion of precisely
the last row tested, leaving all later prefix spaces unchanged. -/
theorem scan (prev : Ready k D) (hD : 1 ≤ D) (left : ℕ) :
    ∀ {Ω : Type 1} (u : Ω → Task (k+1) D), (∀ i, Cons (u i)) →
    (∀ i, LinearIndependent ℚ (overQ (u i).I.sys.T).row) →
    ∀ j (hj : j ≤ k+1), j + left = k+1 → (∀ i, Good (u i) j hj) → Solved u := by
  induction left with
  | zero =>
    intro Ω u hc ht j hj e h
    have : j = k+1 := by omega
    subst j
    exact retained u hD fun i ↦ ⟨(u i).tu,hD,(u i).bounds,(good_iff _ _).mp (h i)⟩
  | succ left ih =>
    intro Ω u hc ht j hj e h
    have hj' : j+1 ≤ k+1 := by omega
    refine split u (goodCode u hj') ?_ ?_
    · exact ih _ (fun i ↦ hc i.1) (fun i ↦ ht i.1) (j+1) hj' (by omega) fun i ↦ i.2
    exact remove prev _ (fun i ↦ hc i.1) (fun i ↦ ht i.1) ⟨j,hj'⟩
      fun i ↦ redundant _ _ (h i.1) i.2

theorem ready (k D : ℕ) (hD : 1 ≤ D) : Ready k D := by
  induction k with
  | zero =>
    intro Ω u _ ht
    exact retained u hD fun i ↦ ⟨(u i).tu,hD,(u i).bounds,(good_iff _ _).mp (start _ (ht i))⟩
  | succ k ih =>
    intro Ω u hc ht
    exact scan ih hD (k+1) u hc ht 0 (Nat.zero_le _) (zero_add _) fun i ↦ start _ (ht i)

theorem solve (k D : ℕ) (hD : 1 ≤ D) : Solved (id : Task k D → Task k D) := by
  let u := (id : Task k D → Task k D)
  refine split u (consProgram u) ?_ ?_
  · apply basis_solve _ (fun i ↦ i.2)
    exact ready k D hD _ (fun i ↦ (show Cons i.1 from i.2).imp (basis_imp i.1))
      fun i ↦ pick_li _
  exact reject _ fun i x hx ↦ i.2 ⟨_,(eqns_cast _ _).mp hx⟩

end orderedEquations_aux_system

/-! ### The final program and its cost bounds -/

namespace orderedEquations_aux_system

open EquationProgram.Bound EquationProgram.Fast Certificates

variable {k D : ℕ}

abbrev dim (u : Task k D) := u.I.size + k
abbrev order (u : Task k D) := u.I.L.m

theorem words : Time (@dim k D) (fun i ↦ (src i).words) := by
  have hp : Time (@dim k D) (fun i ↦ i.I.p) := Small.base.mono fun i ↦ by
    unfold dim Center.Data.size; omega
  have hn : Time (@dim k D) (fun i ↦ i.I.n) := Small.base.mono fun i ↦ by
    unfold dim Center.Data.size; omega
  have hm : Time (@dim k D) order := Small.base.mono fun i ↦ by
    unfold dim order Center.Data.size; omega
  have hk : Time (@dim k D) (fun _ ↦ k) := Small.const k
  have pair := fun {x y : Task k D → ℕ} (a : Time dim x) (b : Time dim y) ↦
    (a.add b).add (.const 1)
  have v := pair hp hp
  have w := pair hn hn
  have ma := pair (hp.mul w) hp
  have labels := pair (pair (hm.mul (pair (hm.mul hm) hm)) hm) (pair (pair (hn.mul hm) hn) hm)
  have en := pair (hn.mul (.const 3)) hn
  have I := pair labels (pair ma (pair v (pair en (pair en (pair w w)))))
  have r := pair (hk.mul (pair w (.const 3))) hk
  refine (pair I r).mono fun i ↦ ?_
  have hm : (Value.integerMatrix i.I.sys.T).words = i.I.p * (i.I.n + i.I.n + 1) + i.I.p + 1 :=
    Value.mat_words (overQ i.I.sys.T)
  simp only [order,Center.Data.input,OrderedRow.input,Value.fractions,Value.integerVector,
    Value.ends,Value.endpoint,Value.words,hm,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,show 1+1+1 = (3 : ℕ) from rfl]
  have := labelWords i.I.L
  omega

/-- For a nonempty row list, its length and the first positive denominator
supply the two units needed by the integer program. -/
theorem prepare {E : Env (Task k D)} (he : E.src = src) (hk : 0 < k) :
    Seed.SP E (fun u ↦ .pair (Seed.seed true) (src u)) := by
  have arg : Seed.SP E src := he ▸ Seed.Run.arg E
  let j : Fin k := ⟨0,hk⟩
  have den := (arg.snd.get (i := fun _ ↦ j) (Seed.Run.zero _)).snd.snd
  have nz (u : Task k D) : ((u.w j).den : ℚ) ≠ 0 := by exact_mod_cast (u.w j).pos.ne'
  have unit : Seed.SP E (fun _ ↦ .rat 1) :=
    (den.divQ den nz).congr fun u ↦ by rw [div_self (nz u)]
  exact ((Seed.Run.one E).both unit).both arg

def Done (k D : ℕ) :=
  ∃ (p : ICode) (t : Task k D → Cost) (a : ∀ u : Task k D, Answer u.I.n),
    (∀ u, IExec p (src u) (t u) (.ipAnswer (a u))) ∧ (∀ u, ok u (a u)) ∧
    PB order dim (fun u ↦ (t u).time) ∧
    PB order (fun u ↦ dim u + (src u).width) (fun u ↦ (t u).bits)

theorem positive (hk : 0 < k) (hD : 1 ≤ D) : Done k D := by
  obtain ⟨a,⟨p,t,h,ht,hb⟩,valid⟩ := solve k D hD
  let N := fun u : Task k D ↦ (src u).words + (t u).time
  let W := fun u : Task k D ↦ (src u).width + (t u).bits
  let E : Env (Task k D) := ⟨fun _ ↦ silent,N,src,fun u B ↦ W u ≤ B,
    Small.base.mono fun _ ↦ Nat.le_add_right ..,
    Small.budget fun _ _ h ↦ (Nat.le_add_right ..).trans h⟩
  have fit : Seed.Integral.Fits E.N E.pre src := ⟨E.words,E.width⟩
  have same := fit.first.pair fit.second
  have padded := same.pair (fit.second.pair same)
  have begun := padded.comp (Seed.Integral.start (fun _ ↦ hk) padded.out)
  have unit := (begun.comp begun.out.first).pair same
  obtain ⟨_,prep⟩ := Seed.Integral.discrete (E := E) (fun _ ↦ rfl) (prepare rfl hk)
  have run : ISP E (fun u ↦ .ipAnswer (a u)) :=
    ⟨p,t,h,Small.base.mono fun _ ↦ Nat.le_add_left ..,
      Small.budget fun _ _ h ↦ (Nat.le_add_left ..).trans h⟩
  obtain ⟨_,execute⟩ := Seed.Integral.simulated run
  have assembly := unit.comp (prep.comp execute)
  obtain ⟨s,hs,ts,e,bs⟩ := assembly
  have word : PB (@order k D) dim (fun u ↦ (src u).words) := ofTime words
  have hn : PB order dim N := word.add (word.comp ht)
  let L := fun u : Task k D ↦ dim u + (src u).width
  have hw : PB order L (fun u ↦ (src u).width) := base.mono fun _ ↦ Nat.le_add_left ..
  have bw : PB order L W :=
    hw.add (((word.enlarge fun _ ↦ Nat.le_add_right ..).add hw).comp hb)
  exact ⟨_,s,a,hs,valid,hn.comp (ofTime ts),
    ((hn.enlarge fun _ ↦ Nat.le_add_right ..).add bw).comp
      ⟨fun _ ↦ e,fun _ ↦ 1,.const _,fun u ↦ by rw [one_mul]; exact bs u (W u) le_rfl⟩⟩

end orderedEquations_aux_system

namespace orderedEquations_aux_system

open EquationProgram.Bound EquationProgram.Fast

variable {k D : ℕ}

theorem empty_ok (u : Task 0 D) (a : Answer u.I.n) (h : u.I.problem.Correct a) : ok u a := by
  cases a <;> simpa [ok,OrderedRow.Correct,Instance.Correct,Outcome,Center.Data.problem] using h

/-- With no additional equations, simply project the instance and run
the totally unimodular optimization program. -/
theorem empty (D : ℕ) : Done 0 D := by
  obtain ⟨p,d,e,hd,he,h⟩ := tuOptimization
  let P := fun (u : Task 0 D) y ↦ ∃ a, y = Value.ipAnswer a ∧ u.I.problem.Correct a
  obtain ⟨C,hC⟩ := uniform (fun u : Task 0 D ↦ u.I.L)
    (fun u c ↦ Runs p (d u.I.L.m) (e u.I.L.m) u.I.size u.I.input (P u) c)
    (fun _ _ _ le ↦ EquationProgram.Fast.runMono le) (by
      intro G _ _
      obtain ⟨C,hC⟩ := h G
      exact ⟨C,fun u iso ↦ hC u.I iso u.tu⟩)
  choose t y run _ ht hb ho using hC
  choose a ha valid using ho
  let c := fun u : Task 0 D ↦ Cost.step (src u) u.I.input
  refine ⟨.comp (.rational (.prim .fst)) p,fun u ↦ (c u).join (t u),a,
    fun u ↦ ?_,fun u ↦ empty_ok _ _ (valid u),?_,?_⟩
  · rw [← ha]
    exact .comp (.rational (.prim rfl)) (run u)
  · have hw : PB (@order 0 D) dim (fun u ↦ (src u).words) := ofTime words
    have hi : PB (@order 0 D) dim (fun u ↦ u.I.input.words) := hw.mono fun u ↦ by
      simp only [Value.words]; omega
    have hw' := (hw.add hi).add (.const 1)
    have hs : PB (@order 0 D) dim (fun u ↦ (c u).time) := by
      exact (hw'.mul hw').mono fun u ↦ by simp [c,Cost.step,pow_two]
    exact (hs.add ⟨d,C,hd,ht⟩).add (.const 1)
  · let L := fun u : Task 0 D ↦ dim u + (src u).width
    have hw : PB order L (fun u ↦ (c u).bits) := base.mono fun u ↦ by
      simp only [L,c,Cost.step,src,Value.width]; omega
    have hs : PB order L (fun u ↦ u.I.size + u.I.input.width) := base.mono fun u ↦ by
      simp only [L,dim,Value.width]; omega
    exact hw.maxB (hs.comp ⟨e,C,he,hb⟩)

theorem complete (k D : ℕ) (hD : 1 ≤ D) : Done k D := by
  rcases k with _|k
  · exact empty D
  exact positive (Nat.succ_pos _) hD

end orderedEquations_aux_system

open orderedEquations_aux_system

/-- Theorem 10.1 (Ordered equations).
For fixed k and D, one program adds k ordered equations with integral rows and rational
targets to (1.1). For each fixed G it returns the outputs of Theorem 1.1 in deterministic
strongly polynomial time, with time and register-size degrees computable from |G|.
The phrase “does not verify the bounds” adds no formal condition
beyond the promise μ(row Hᵢ) ≤ D for every prefix. The trial in Lemma G.1 adds its own checks
and works equally well if the program also verifies the height bounds. -/
theorem orderedEquations (k D : ℕ) (hD : 1 ≤ D) :
    ∃ (p : ICode) (d e : ℕ → ℕ), Computable d ∧ Computable e ∧
      ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      ∀ (I : Center.Data) (rows : Fin k → OrderedRow I.n),
        (I.L.G ≃+ G) → TotallyUnimodular I.sys.T → OrderedRow.PrefixBounds I.sys.T rows D →
        let input := Value.pair I.input (.vec k fun j ↦ (rows j).input)
        Solves p (d I.L.m) (e I.L.m) (I.size + k) input (OrderedRow.Correct I rows) C := by
  obtain ⟨p,t,a,run,valid,⟨d,A,hd,ht⟩,⟨e,B,he,hb⟩⟩ := complete k D hD
  refine ⟨p,d,e,hd,he,?_⟩
  intro G _ _
  refine ⟨A (Fintype.card G) + B (Fintype.card G),?_⟩
  intro I rows iso tu bounds
  let u : Task k D := ⟨I,rows,tu,hD,bounds⟩
  have hm : order u = Fintype.card G :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr (I.L.e.trans iso.toEquiv))
  refine ⟨t u,_,run u,(Seed.Integral.noCalls (run u)).1,?_,?_,a u,rfl,valid u⟩
  · exact (ht u).trans (Nat.mul_le_mul_right _ (by rw [hm]; exact Nat.le_add_right ..))
  exact (hb u).trans (Nat.mul_le_mul_right _ (by rw [hm]; exact Nat.le_add_left ..))

end GroupConstrainedIP

end GroupOptimization
