import GroupOptimization.CongruencySubmodular.PositiveTransversal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Odd closed walks and an integral vertex price -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

structure Graph (V : Type) where
  adj : V → V → Prop
  sym : ∀ ⦃x y⦄, adj x y → adj y x

variable {V : Type}

def Independent (G : Graph V) (S : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.adj x y

def Proper (G : Graph V) (A : Finset V) (b : V → Bool) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → G.adj x y → b x ≠ b y

def length (a : V → ℤ) (x y : V) := (a x + a y).toNat

def Nonneg (G : Graph V) (A : Finset V) (a : V → ℤ) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → G.adj x y → 0 ≤ a x + a y

/-- Parity toggles on every step, including a step of length zero. -/
inductive Walk (G : Graph V) (A : Finset V) (a : V → ℤ) : V → V → Bool → ℕ → Prop
  | nil {x} (mem : x ∈ A) : Walk G A a x x false 0
  | step {x y z b l} (mem : x ∈ A) (edge : G.adj x y) (tail : Walk G A a y z b l) :
      Walk G A a x z (!b) (length a x y + l)

def Odd (G : Graph V) (A : Finset V) : Prop :=
  ∃ x n, Walk G A 0 x x true n

def Pack (G : Graph V) (A : Finset V) (r : ℕ) : Prop :=
  ∀ {m : ℕ} (B : Fin m → Finset V), (∀ i, B i ⊆ A) →
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) → (∀ i, Odd G (B i)) → m ≤ r

def Girth (G : Graph V) (A : Finset V) (a : V → ℤ) (g : ℕ) : Prop :=
  ∀ x n, Walk G A a x x true n → g ≤ n

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Parity and length under walk operations -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Walk

variable {V : Type} {G : Graph V} {A B : Finset V} {a : V → ℤ}
  {x y z : V} {b c : Bool} {l n : ℕ}

theorem start (h : Walk G A a x y b l) : x ∈ A := by
  cases h with
  | nil hx => exact hx
  | step hx _ _ => exact hx

theorem finish (h : Walk G A a x y b l) : y ∈ A := by
  induction h with
  | nil hx => exact hx
  | step _ _ _ ih => exact ih

theorem mono (h : Walk G A a x y b l) (sub : A ⊆ B) : Walk G B a x y b l := by
  induction h with
  | nil hx => exact .nil (sub hx)
  | step hx e _ ih => exact .step (sub hx) e ih

theorem change (h : Walk G A a x y b l) (p : V → ℤ) : ∃ k, Walk G A p x y b k := by
  induction h with
  | nil hx => exact ⟨_, .nil hx⟩
  | step hx e _ ih =>
    obtain ⟨_, t⟩ := ih
    exact ⟨_, .step hx e t⟩

theorem edge (a : V → ℤ) (hx : x ∈ A) (hy : y ∈ A) (e : G.adj x y) :
    Walk G A a x y true (length a x y) :=
  .step hx e (.nil hy)

theorem append (h : Walk G A a x y b l) (t : Walk G A a y z c n) :
    Walk G A a x z (b ^^ c) (l+n) := by
  induction h with
  | nil => simpa using t
  | @step x y u b l hx e _ ih =>
    rw [Nat.add_assoc, show (!b ^^ c) = !(b ^^ c) by cases b <;> cases c <;> rfl]
    exact .step hx e (ih t)

theorem reverse (h : Walk G A a x y b l) : Walk G A a y x b l := by
  induction h with
  | nil hx => exact .nil hx
  | @step x y z b l hx e t ih =>
    have eq : length a x y = length a y x := by rw [length, length, add_comm]
    rw [eq, Nat.add_comm, show (!b) = (b ^^ true) by cases b <;> rfl]
    exact ih.append (edge a t.start hx (G.sym e))

end GroupOptimization.DeltaModularIP.Shared.Stable.Walk

/-! # Packing odd walks and coloring the remainder

Select a common representative for the vertices reachable from each
vertex. Equal parities at adjacent vertices would give an odd walk
back to the starting point through their common representative.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

theorem bipartition :
    open Matrix in
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V),
      ¬ Odd G A → ∃ b, Proper G A b := by
  intro V _ G A noOdd
  by_cases h : Nonempty V
  · let reach := fun x y ↦ ∃ b l, Walk G A 0 x y b l
    let root := fun x ↦ Classical.epsilon (reach x)
    let color := fun x ↦ Classical.epsilon (fun b ↦ ∃ l, Walk G A 0 x (root x) b l)
    have path (x) (hx : x ∈ A) : ∃ l, Walk G A 0 x (root x) (color x) l := by
      have ex : ∃ y, reach x y := ⟨x, false, 0, .nil hx⟩
      exact Classical.epsilon_spec (show reach x (root x) from Classical.epsilon_spec ex)
    refine ⟨color, ?_⟩
    intro x hx y hy e eq
    have same : root x = root y := by
      apply congrArg Classical.epsilon
      funext z
      apply propext
      constructor
      · rintro ⟨b,l,t⟩
        exact ⟨_,_,.step hy (G.sym e) t⟩
      rintro ⟨b,l,t⟩
      exact ⟨_,_,.step hx e t⟩
    obtain ⟨_,p⟩ := path x hx
    obtain ⟨_,q⟩ := path y hy
    rw [same, eq] at p
    have closed := Walk.step hx e (q.append p.reverse)
    rw [show (color y ^^ color y) = false by cases color y <;> rfl] at closed
    exact noOdd ⟨x,_,closed⟩
  exact ⟨fun _ ↦ false, fun x ↦ (h ⟨x⟩).elim⟩

variable {V : Type} {G : Graph V} {A : Finset V} {r : ℕ}

theorem Pack.peel (h : Pack G A (r+1)) (B : Finset V) (sub : B ⊆ A) (odd : Odd G B) :
    Pack G (A \ B) r := by
  intro m C inside dis cycles
  have sep (i : Fin m) : Disjoint (C i) B :=
    disjoint_left.mpr fun _ hx ↦ (mem_sdiff.mp (inside i hx)).2
  refine Nat.le_of_succ_le_succ (h (Fin.cons B C) ?_ ?_ ?_)
  · intro i
    cases i using Fin.cases with
    | zero => exact sub
    | succ i => simpa using (inside i).trans sdiff_subset
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · exact (sep _).symm
    · exact sep _
    · exact dis (fun eq ↦ ne (congrArg Fin.succ eq))
  · intro i
    cases i using Fin.cases with
    | zero => exact odd
    | succ i => simpa using cycles i

theorem Pack.no_odd (h : Pack G A 0) : ¬ Odd G A := by
  intro odd
  exact Nat.not_succ_le_zero 0 (h (fun _ : Fin 1 ↦ A) (fun _ ↦ Subset.rfl)
    (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim) (fun _ ↦ odd))

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Covering a shortest odd walk with four centers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

variable {V : Type}

structure Roads (G : Graph V) (A : Finset V) (a : V → ℤ) (g : ℕ) where
  dist : V → V → ℕ
  color : V → V → Bool
  le : ∀ ⦃x y b n⦄, Walk G A a x y b n → dist x y ≤ n
  step : ∀ z ∈ A, ∀ x ∈ A, ∀ y ∈ A, G.adj x y → dist z x ≤ dist z y + length a x y
  proper : ∀ z ∈ A, ∀ x ∈ A, ∀ y ∈ A, G.adj x y →
    dist z x + dist z y + length a x y < g → color z x ≠ color z y

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Price intervals and peeling a shortest odd walk -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

variable {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}

/-- The common radius is (g+t+1/2)/4. A center marks a vertex
when the distance to this radius is at most its absolute price. -/
def stripe (g d : ℕ) (p : ℤ) (t : ℕ) : Prop :=
  4*(d : ℤ) - 4*|p| ≤ (g : ℤ) + t ∧ (g : ℤ) + t < 4*(d : ℤ) + 4*|p|

/-- Simultaneous marks at opposite prices do not contribute. -/
def charge (p q : ℤ) (x y : Prop) : Prop :=
  (0 ≤ p ∧ x ∧ (0 ≤ q ∨ ¬ y)) ∨ (0 ≤ q ∧ y ∧ (0 ≤ p ∨ ¬ x))

namespace Roads

variable (R : Roads G A a g) (C : Finset V)

def marked (t : ℕ) (x : V) : Prop := ∃ z ∈ C, stripe g (R.dist z x) (a x) t

def balls (t : ℕ) (x : V) : Finset V := C.filter fun z ↦ 4*R.dist z x ≤ g + t

def costs (x y : V) (t : ℕ) : Prop :=
  charge (a x) (a y) (R.marked C t x) (R.marked C t y)

end Roads

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Interval containment and the colors of unmarked neighbors -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Wave

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g t : ℕ}
    {R : Roads G A a g} {C : Finset V} {x y z : V}

theorem marked_neighbor (sub : C ⊆ A) (nn : Nonneg G A a)
    (hx : x ∈ A) (hy : y ∈ A) (edge : G.adj x y)
    (mx : R.marked C t x) (neg : a x < 0) : R.marked C t y ∧ 0 ≤ a y := by
  obtain ⟨z, hz, h⟩ := mx
  have cost := nn hx hy edge
  have pos : 0 ≤ a y := by omega
  have left := R.step z (sub hz) x hx y hy edge
  have right := R.step z (sub hz) y hy x hx (G.sym edge)
  unfold length at left right
  refine ⟨⟨z, hz, ?_⟩, pos⟩
  simp only [stripe, abs_of_neg neg, abs_of_nonneg pos] at h ⊢
  omega

private theorem deep (nx : ¬ R.marked C t x) (hz : z ∈ R.balls C t x) :
    4 * (R.dist z x : ℤ) + 4 * |a x| ≤ (g : ℤ) + t := by
  obtain ⟨hc, close⟩ := mem_filter.mp hz
  have miss : ¬ stripe g (R.dist z x) (a x) t := fun h ↦ nx ⟨z, hc, h⟩
  have := abs_nonneg (a x)
  unfold stripe at miss
  omega

private theorem balls_sub (sub : C ⊆ A)
    (hx : x ∈ A) (hy : y ∈ A) (edge : G.adj x y)
    (nx : ¬ R.marked C t x) (ny : ¬ R.marked C t y) :
    R.balls C t x ⊆ R.balls C t y := by
  intro z hz
  have hc := (mem_filter.mp hz).1
  have step := R.step z (sub hc) y hy x hx (G.sym edge)
  have left := deep nx hz
  have right : ¬ stripe g (R.dist z y) (a y) t := fun h ↦ ny ⟨z, hc, h⟩
  refine mem_filter.mpr ⟨hc, ?_⟩
  have := le_abs_self (a x)
  have := le_abs_self (a y)
  have := abs_nonneg (a x)
  have := abs_nonneg (a y)
  unfold length at step
  unfold stripe at right
  omega

theorem balls_eq (sub : C ⊆ A)
    (hx : x ∈ A) (hy : y ∈ A) (edge : G.adj x y)
    (nx : ¬ R.marked C t x) (ny : ¬ R.marked C t y) :
    R.balls C t x = R.balls C t y :=
  Subset.antisymm (balls_sub sub hx hy edge nx ny) (balls_sub sub hy hx (G.sym edge) ny nx)

theorem color_ne (sub : C ⊆ A) (lt : t < g)
    (hx : x ∈ A) (hy : y ∈ A) (edge : G.adj x y)
    (nx : ¬ R.marked C t x) (ny : ¬ R.marked C t y) (hz : z ∈ R.balls C t x) :
    R.color z x ≠ R.color z y := by
  have left := deep nx hz
  have right := deep ny (balls_sub sub hx hy edge nx ny hz)
  apply R.proper z (sub (mem_filter.mp hz).1) x hx y hy edge
  have := le_abs_self (a x)
  have := le_abs_self (a y)
  have := abs_nonneg (a x)
  have := abs_nonneg (a y)
  unfold length
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable.Wave

/-! # A stable set missing few weighted edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V]

/-- The masses can be oriented arbitrarily, including use of both
orientations at once. -/
structure Loads (G : Graph V) (A : Finset V) (μ : V → V → ℚ) : Prop where
  nonneg : ∀ x y, 0 ≤ μ x y
  supported : ∀ x y, μ x y ≠ 0 → x ∈ A ∧ y ∈ A ∧ G.adj x y

def price (μ : V → V → ℚ) (a : V → ℤ) : ℚ :=
  ∑ x, ∑ y, μ x y * (length a x y : ℚ)

def restrict (μ : V → V → ℚ) (B : Finset V) (x y : V) : ℚ :=
  if x ∈ B ∧ y ∈ B then μ x y else 0

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Peeling while charging both ends of an edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V]

def mass (μ : V → V → ℚ) (x : V) : ℚ := ∑ y, (μ x y + μ y x)

def total (w : V → ℚ) (A : Finset V) : ℚ := ∑ x ∈ A, w x

def bit (S : Finset V) (x : V) : ℚ := if x ∈ S then 1 else 0

/-- While a positive endpoint is active, any adjacent negative
endpoint from the original region is also active. -/
def Guarded (G : Graph V) (U A : Finset V) (a : V → ℤ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ A, G.adj x y → a x < 0 → x ∈ A

def Roads.bias {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}
    (R : Roads G A a g) (C : Finset V) (t : ℕ) (x : V) : ℚ :=
  if x ∈ A ∧ R.marked C t x then (if a x < 0 then -1 else 1) else 0

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Signed motions on the changed positions of a half-integral solution -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Motion

structure Rules (V : Type) where
  changed : Finset V
  arrow : V → V → Prop
  conflict : V → V → Prop
  symm : ∀ {i j}, conflict i j → conflict j i
  ends : ∀ {i j}, arrow i j ∨ conflict i j → i ∈ changed ∧ j ∈ changed

variable {V : Type} (R : Rules V)

def forward (S : Finset V) := S ⊆ R.changed ∧ ∀ i j, R.arrow i j → i ∈ S → j ∈ S

def safe (S : Finset V) := forward R S ∧ ∀ i j, R.conflict i j → i ∈ S → j ∉ S

def backward (S : Finset V) := S ⊆ R.changed ∧ ∀ i j, R.arrow i j → j ∈ S → i ∈ S

def pair (P N : Finset V) := forward R P ∧ backward R N ∧
  ∀ i j, R.conflict i j → i ∈ P → j ∈ N

def permits (v : V → ℚ) := (∀ i, i ∉ R.changed → v i = 0) ∧
  (∀ i j, R.arrow i j → v i ≤ v j) ∧ (∀ i j, R.conflict i j → v i + v j ≤ 0)

end Motion

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Counting charged offsets at a single center

With nonnegative prices the charge is covered by the two stripes.
With opposite prices the negative stripe is nested inside the
nonnegative stripe. Only the two outer intervals contribute.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

private theorem interval_count (S : Finset ℕ) (g : ℕ) (lo hi : ℤ)
    (inside : ∀ t ∈ S, lo ≤ (g : ℤ) + t ∧ (g : ℤ) + t < hi) :
    S.card ≤ (hi - lo).toNat := by
  rw [← card_range (hi - lo).toNat]
  refine card_le_card_of_injOn (fun t ↦ ((g : ℤ) + t - lo).toNat) ?_ ?_
  · intro t ht
    have := inside t ht
    apply mem_range.mpr
    dsimp only
    omega
  intro t ht u hu eq
  have := inside t ht
  have := inside u hu
  dsimp only at eq
  omega

private theorem cover_count (S : Finset ℕ) (g : ℕ) (l r u v : ℤ)
    (cover : ∀ t ∈ S, (l ≤ (g : ℤ) + t ∧ (g : ℤ) + t < r) ∨
      (u ≤ (g : ℤ) + t ∧ (g : ℤ) + t < v)) :
    S.card ≤ (r - l).toNat + (v - u).toNat := by
  let first (t : ℕ) := l ≤ (g : ℤ) + t ∧ (g : ℤ) + t < r
  rw [← card_filter_add_card_filter_not (s := S) first]
  refine Nat.add_le_add (interval_count _ g l r fun _ ht ↦ (mem_filter.mp ht).2)
    (interval_count _ g u v ?_)
  intro t ht
  obtain ⟨mem, miss⟩ := mem_filter.mp ht
  exact (cover t mem).resolve_left miss

theorem stripeCount :
    open Matrix in
    ∀ (g d e : ℕ) (p q : ℤ), 0 ≤ p + q → (d : ℤ) ≤ e + (p+q) →
      (e : ℤ) ≤ d + (p+q) →
        ((range g).filter fun t ↦ charge p q (stripe g d p t) (stripe g e q t)).card ≤
          8*(p+q).toNat := by
  intro g d e p q nonneg left right
  by_cases hp : 0 ≤ p
  · by_cases hq : 0 ≤ q
    · apply le_trans (cover_count _ g (4*d - 4*p) (4*d + 4*p) (4*e - 4*q) (4*e + 4*q) ?_)
      · omega
      intro t ht
      have h := (mem_filter.mp ht).2
      simp only [charge, stripe, abs_of_nonneg hp, abs_of_nonneg hq] at h
      exact h.imp (fun m ↦ m.2.1) (fun m ↦ m.2.1)
    apply le_trans (cover_count _ g (4*d - 4*p) (4*e + 4*q) (4*e - 4*q) (4*d + 4*p) ?_)
    · omega
    intro t ht
    have h := (mem_filter.mp ht).2
    simp only [charge, stripe, abs_of_nonneg hp, abs_of_neg (not_le.mp hq)] at h
    omega
  have hq : 0 ≤ q := by omega
  apply le_trans (cover_count _ g (4*e - 4*q) (4*d + 4*p) (4*d - 4*p) (4*e + 4*q) ?_)
  · omega
  intro t ht
  have h := (mem_filter.mp ht).2
  simp only [charge, stripe, abs_of_neg (not_le.mp hp), abs_of_nonneg hq] at h
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Combining charges from up to four centers

Any charged offset has a center witnessing the positive-side mark.
If the other price is negative, that endpoint is unmarked at every
center, in particular at the same witness.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

theorem markCount :
    open Matrix in
    ∀ {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ} (R : Roads G A a g)
      (C : Finset V), C ⊆ A → C.card ≤ 4 → Nonneg G A a →
      ∀ x ∈ A, ∀ y ∈ A, G.adj x y →
        ((range g).filter (R.costs C x y)).card ≤ 32*length a x y := by
  intro V G A a g R C sub size prices x hx y hy edge
  let events (z : V) := (range g).filter fun t ↦
    charge (a x) (a y) (stripe g (R.dist z x) (a x) t) (stripe g (R.dist z y) (a y) t)
  have cover : (range g).filter (R.costs C x y) ⊆ C.biUnion events := by
    intro t ht
    obtain ⟨mem, paid⟩ := mem_filter.mp ht
    rcases paid with ⟨pos, ⟨z, hz, hit⟩, other⟩ | ⟨pos, ⟨z, hz, hit⟩, other⟩
    · exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem, Or.inl ⟨pos, hit,
        other.imp_right fun miss seen ↦ miss ⟨z, hz, seen⟩⟩⟩⟩
    exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem, Or.inr ⟨pos, hit,
      other.imp_right fun miss seen ↦ miss ⟨z, hz, seen⟩⟩⟩⟩
  have cost (z) (hz : z ∈ C) : (events z).card ≤ 8 * length a x y := by
    have nn := prices hx hy edge
    have left := R.step z (sub hz) x hx y hy edge
    have right := R.step z (sub hz) y hy x hx (G.sym edge)
    unfold length at left right
    exact stripeCount g _ _ _ _ nn (by omega) (by omega)
  exact (card_le_card cover).trans ((card_biUnion_le_card_mul C events _ cost).trans
    ((Nat.mul_le_mul_right _ size).trans_eq (Nat.mul_assoc 4 8 _).symm))

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Charging both endpoints of an oriented edge

An independent set collects exactly one endpoint charge from every
edge it meets. Each missed edge therefore contributes twice its load
to the deficit.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

theorem chargeSum (μ : V → V → ℚ) (b : V → ℚ) :
    ∑ x, mass μ x * b x = ∑ x, ∑ y, μ x y * (b x + b y) := by
  simp only [mass, sum_mul, add_mul, mul_add, sum_add_distrib]
  exact congrArg (_ + ·) (sum_comm)

theorem bitSum (w : V → ℚ) (A : Finset V) :
    ∑ x, w x * bit A x = total w A := by
  simp [bit, mul_ite, total]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Total bias along one edge

For two nonnegative prices count the endpoints separately, so simultaneous
marks contribute twice. With a negative price, the guard keeps that
endpoint active whenever its neighbor is active. Simultaneous marks then
cancel, and only charged offsets can give a positive contribution.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

private theorem count_offsets {g N : ℕ} (P : ℕ → Prop) (w : ℕ → ℚ)
    (count : ((range g).filter P).card ≤ 32*N)
    (bound : ∀ t, w t ≤ if P t then 1 else 0) :
    ∑ t ∈ range g, w t ≤ (32 : ℚ) * N := by
  refine (sum_le_sum (s := range g) (fun t _ ↦ bound t)).trans ?_
  rw [sum_boole]
  exact_mod_cast count

variable {V : Type} {G : Graph V} {U A : Finset V} {a : V → ℤ} {g : ℕ}

private theorem single (R : Roads G A a g) (C : Finset V) (few : C.card ≤ 4)
    (x : V) (pos : 0 ≤ a x) :
    ∑ t ∈ range g, R.bias C t x ≤ (32 : ℚ) * (a x).toNat := by
  let events (z : V) := (range g).filter fun t ↦ stripe g (R.dist z x) (a x) t
  have cost (z) (_ : z ∈ C) : (events z).card ≤ 8 * (a x).toNat := by
    have h := stripeCount g (R.dist z x) (R.dist z x) (a x) 0 (by omega) (by omega) (by omega)
    rw [add_zero] at h
    apply le_trans _ h
    apply card_le_card
    intro t ht
    obtain ⟨mem, hit⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem, Or.inl ⟨pos, hit, Or.inl le_rfl⟩⟩
  apply count_offsets (fun t ↦ R.marked C t x) (fun t ↦ R.bias C t x)
  · have cover : (range g).filter (fun t ↦ R.marked C t x) ⊆ C.biUnion events := by
      intro t ht
      obtain ⟨mem, z, hz, hit⟩ := mem_filter.mp ht
      exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem, hit⟩⟩
    exact (card_le_card cover).trans ((card_biUnion_le_card_mul C events _ cost).trans
      ((Nat.mul_le_mul_right _ few).trans_eq (Nat.mul_assoc 4 8 _).symm))
  intro t
  by_cases active : x ∈ A <;> by_cases hit : R.marked C t x <;>
    simp [Roads.bias, active, hit, not_lt.mpr pos]

private theorem opposite (R : Roads G A a g) (C : Finset V) (sub : C ⊆ A)
    (few : C.card ≤ 4) (inside : A ⊆ U) (nn : Nonneg G U a) (guard : Guarded G U A a)
    {x y : V} (hy : y ∈ U) (e : G.adj x y) (pos : 0 ≤ a x) (neg : a y < 0) :
    (∑ t ∈ range g, (R.bias C t x + R.bias C t y)) ≤ (32 : ℚ) * length a x y := by
  by_cases active : x ∈ A
  · have other := guard y hy x active (G.sym e) neg
    have localNN : Nonneg G A a := fun _ u _ v ↦ nn (inside u) (inside v)
    apply count_offsets (R.costs C x y) _ (markCount R C sub few localNN x active y other e)
    intro t
    by_cases hx : R.marked C t x <;> by_cases ht : R.marked C t y <;>
      simp [Roads.bias, Roads.costs, charge, active, other, hx, ht, pos, neg, not_le.mpr neg,
        not_lt.mpr pos]
  apply le_trans (b := (0 : ℚ)) _ (by positivity)
  apply sum_nonpos
  intro t _
  by_cases hit : y ∈ A ∧ R.marked C t y <;> simp [Roads.bias, active, hit, neg]

theorem biasBound [Fintype V] (R : Roads G A a g) (C : Finset V) (sub : C ⊆ A)
    (few : C.card ≤ 4) (inside : A ⊆ U) (nn : Nonneg G U a) (guard : Guarded G U A a)
    (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U) (e : G.adj x y) :
    (∑ t ∈ range g, (R.bias C t x + R.bias C t y)) ≤ (32 : ℚ) * length a x y := by
  have nonneg := nn hx hy e
  by_cases px : 0 ≤ a x
  · by_cases py : 0 ≤ a y
    · have len : length a x y = (a x).toNat + (a y).toNat := by unfold length; omega
      rw [sum_add_distrib, len, Nat.cast_add, mul_add]
      exact add_le_add (single R C few x px) (single R C few y py)
    exact opposite R C sub few inside nn guard hy e px (not_le.mp py)
  have h := opposite R C sub few inside nn guard hx (G.sym e) (by omega) (not_le.mp px)
  simpa only [sum_add_distrib, length, add_comm] using h

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Averaging a common radius over all edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

theorem radiusBound (hg : 0 < g) (h : Loads G U μ) (f : ℕ → V → V → ℚ)
    (each : ∀ x ∈ U, ∀ y ∈ U, G.adj x y →
      (∑ i ∈ range g, f i x y) ≤ 32 * (length a x y : ℚ)) :
    ∃ t < g, (g : ℚ) * (∑ x, ∑ y, μ x y * f t x y) ≤ 32 * price μ a := by
  let p := fun i ↦ ∑ x, ∑ y, μ x y * f i x y
  have avg : (∑ i ∈ range g, p i) ≤ 32 * price μ a := by
    unfold p price
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro x _
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro y _
    by_cases hz : μ x y = 0
    · simp [hz]
    obtain ⟨hx,hy,e⟩ := h.supported x y hz
    rw [← mul_sum,mul_left_comm (32 : ℚ)]
    exact mul_le_mul_of_nonneg_left (each x hx y hy e) (h.nonneg x y)
  obtain ⟨i,hi,low⟩ := exists_min_image (range g) p ⟨0,mem_range.mpr hg⟩
  have le := sum_le_sum (s := range g) (f := fun _ ↦ p i) (g := p) low
  refine ⟨i,mem_range.mp hi,?_⟩
  simpa only [sum_const,card_range,nsmul_eq_mul] using le.trans avg

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # A radius of small signed charge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A B C S U : Finset V}
    {a : V → ℤ} {d g r : ℕ} {μ : V → V → ℚ}

theorem cheapBias :
    open Matrix in
    ∀ {V : Type} [Fintype V] {G : Graph V} {U A : Finset V} {a : V → ℤ} {g : ℕ}
      (R : Roads G A a g) (C : Finset V), C ⊆ A → C.card ≤ 4 →
      A ⊆ U → Nonneg G U a → Guarded G U A a → 0 < g → ∀ μ, Loads G U μ →
        ∃ t < g, (g : ℚ) * (∑ x, mass μ x * R.bias C t x) ≤ 32 * price μ a := by
  intro V _ G U A a g R C sub few inside nn guard pos μ h
  obtain ⟨t,lt,le⟩ := radiusBound pos h
    (fun i x y ↦ R.bias C i x + R.bias C i y) (biasBound R C sub few inside nn guard)
  exact ⟨t,lt,by rw [chargeSum]; exact le⟩

theorem Loads.price_nonneg (h : Loads G U μ) (a : V → ℤ) : 0 ≤ price μ a :=
  sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (h.nonneg x y) (by positivity)

theorem bias_cost (R : Roads G A a g) (C : Finset V) (sub : C ⊆ A) (few : C.card ≤ 4)
    (inside : A ⊆ U) (nn : Nonneg G U a) (guard : Guarded G U A a)
    (h : Loads G U μ) (hd : 0 < d) (le : 2*d ≤ g) :
    ∃ t < g, (d : ℚ) * (∑ x, mass μ x * R.bias C t x) ≤ 16 * price μ a := by
  obtain ⟨t,lt,cost⟩ := cheapBias R C sub few inside nn guard (by omega) μ h
  refine ⟨t,lt,?_⟩
  have bound : 2*(d : ℚ) ≤ g := by exact_mod_cast le
  have nonneg := h.price_nonneg a
  rcases le_total 0 (∑ x, mass μ x * R.bias C t x) with low | high
  · linarith [mul_le_mul_of_nonneg_right bound low]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) high).trans (by positivity)

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Peeling with both colors of the unmarked region -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Wave
open scoped Classical

variable {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}

private def colored (R : Roads G A a g) (D : Finset V) (x : V) (d : Bool) : Prop :=
  ∃ h : D.Nonempty, R.color (Classical.choose h) x = d

/-- A marked negative vertex is selected twice, a marked nonnegative
vertex never, and an unmarked vertex outside the remainder exactly once. -/
theorem twoColors :
    open Matrix in
    ∀ {V : Type} [Fintype V] {G : Graph V} {U A : Finset V} {a : V → ℤ} {g : ℕ}
      (R : Roads G A a g) (C : Finset V), C ⊆ A → Nonneg G A a → Guarded G U A a →
        ∀ t < g, ∃ (B : Finset V) (S : Bool → Finset V),
          B ⊆ A ∧ Guarded G U B a ∧
          (∀ x ∈ B, ∀ z ∈ C, g < 4*R.dist z x) ∧
          (∀ d, S d ⊆ A \ B ∧ Independent G (S d) ∧ ∀ x ∈ S d, ∀ y ∈ B, ¬ G.adj x y) ∧
          ∀ x, bit A x - bit B x - bit (S false) x - bit (S true) x = R.bias C t x := by
  intro V _ G U A a g R C sub nn guard t lt
  let B := A.filter fun x ↦ ¬ R.marked C t x ∧ ¬ (R.balls C t x).Nonempty
  let S (d : Bool) := A.filter fun x ↦ (R.marked C t x ∧ a x < 0) ∨
    (¬ R.marked C t x ∧ colored R (R.balls C t x) x d)
  refine ⟨B, S, filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro x xu y by' edge neg
    obtain ⟨hy, ny, empty⟩ := mem_filter.mp by'
    have hx := guard x xu y hy edge neg
    have nx : ¬ R.marked C t x := fun mx ↦ ny (marked_neighbor sub nn hx hy edge mx neg).1
    exact mem_filter.mpr ⟨hx, nx, by rw [balls_eq sub hx hy edge nx ny]; exact empty⟩
  · intro x hx z hz
    have empty := (mem_filter.mp hx).2.2
    by_contra! close
    exact empty ⟨z, mem_filter.mpr ⟨hz, by omega⟩⟩
  · intro d
    refine ⟨?_, ?_, ?_⟩
    · intro x sx
      obtain ⟨hx, pick⟩ := mem_filter.mp sx
      refine mem_sdiff.mpr ⟨hx, fun bx ↦ ?_⟩
      obtain ⟨_, nx, empty⟩ := mem_filter.mp bx
      rcases pick with ⟨mx, _⟩ | ⟨_, h, _⟩
      · exact nx mx
      exact empty h
    · intro x sx y sy edge
      obtain ⟨hx, left⟩ := mem_filter.mp sx
      obtain ⟨hy, right⟩ := mem_filter.mp sy
      rcases left with ⟨mx, neg⟩ | ⟨nx, h, col⟩
      · obtain ⟨my, pos⟩ := marked_neighbor sub nn hx hy edge mx neg
        exact right.elim (fun k ↦ pos.not_gt k.2) (fun k ↦ k.1 my)
      rcases right with ⟨my, neg⟩ | ⟨ny, pick⟩
      · exact nx (marked_neighbor sub nn hy hx (G.sym edge) my neg).1
      rw [← balls_eq sub hx hy edge nx ny] at pick
      obtain ⟨_, col'⟩ := pick
      exact color_ne sub lt hx hy edge nx ny (Classical.choose_spec h) (col.trans col'.symm)
    · intro x sx y by' edge
      obtain ⟨hx, left⟩ := mem_filter.mp sx
      obtain ⟨hy, ny, empty⟩ := mem_filter.mp by'
      rcases left with ⟨mx, neg⟩ | ⟨nx, h, _⟩
      · exact ny (marked_neighbor sub nn hx hy edge mx neg).1
      exact empty (balls_eq sub hx hy edge nx ny ▸ h)
  · intro x
    by_cases hx : x ∈ A
    · by_cases mx : R.marked C t x
      · by_cases neg : a x < 0 <;> simp [bit, S, B, Roads.bias, hx, mx, neg]
      by_cases h : (R.balls C t x).Nonempty
      · have eq (d : Bool) : colored R (R.balls C t x) x d ↔ R.color (Classical.choose h) x = d :=
          ⟨fun ⟨_, hd⟩ ↦ hd, fun hd ↦ ⟨h, hd⟩⟩
        have bx : x ∉ B := fun hb ↦ (mem_filter.mp hb).2.2 h
        cases col : R.color (Classical.choose h) x <;> simp [bit, S, Roads.bias, hx, mx, bx, eq, col]
      have miss (d : Bool) : ¬ colored R (R.balls C t x) x d := fun ⟨e, _⟩ ↦ h e
      have bx : x ∈ B := mem_filter.mpr ⟨hx, mx, h⟩
      simp [bit, S, Roads.bias, hx, mx, bx, miss]
    simp [bit, S, B, Roads.bias, hx]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Covering a walk by balls of radius one quarter of its length -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} {G : Graph V} {A : Finset V} {a : V → ℤ} {g : ℕ}

/-- Scan the walk backwards, adding a center when the preceding one is too
far away. Each new center consumes at least g+1 units of quadrupled length.
The distance to the current center records the unused part. -/
private theorem cover_walk (R : Roads G A a g) {x y : V} {b : Bool} {n : ℕ}
    (w : Walk G A a x y b n) :
    ∃ B : Finset V, B ⊆ A ∧ Walk G B a x y b n ∧
      ∃ C : Finset V, C ⊆ A ∧ (∀ u ∈ B, ∃ v ∈ C, 4 * R.dist v u ≤ g) ∧
        ∃ v ∈ C, C.card * (g+1) + 4 * R.dist v x ≤ 4*n + (g+1) := by
  have self (t : V) (ht : t ∈ A) : R.dist t t = 0 := Nat.eq_zero_of_le_zero (R.le (.nil ht))
  induction w with
  | @nil x hx =>
    refine ⟨{x}, singleton_subset_iff.mpr hx, .nil (mem_singleton_self _),
      {x}, singleton_subset_iff.mpr hx, ?_, x, mem_singleton_self _, ?_⟩
    · intro u hu
      rw [mem_singleton.mp hu]
      exact ⟨x, mem_singleton_self _, by simp [self x hx]⟩
    · simp [self x hx]
  | @step x y z b l hx edge tail ih =>
    obtain ⟨B, sub, walk, C, inside, cover, v, hv, cost⟩ := ih
    refine ⟨insert x B, insert_subset_iff.mpr ⟨hx, sub⟩,
      .step (mem_insert_self _ _) edge (walk.mono (subset_insert _ _)), ?_⟩
    have step := R.step v (inside hv) x hx y tail.start edge
    by_cases near : 4 * R.dist v x ≤ g
    · refine ⟨C, inside, ?_, v, hv, by omega⟩
      intro u hu
      rcases mem_insert.mp hu with rfl | old
      · exact ⟨v, hv, near⟩
      exact cover u old
    · refine ⟨insert x C, insert_subset_iff.mpr ⟨hx, inside⟩, ?_, x, mem_insert_self _ _, ?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl | old
        · exact ⟨_, mem_insert_self _ _, by simp [self _ hx]⟩
        obtain ⟨t, ht, hdist⟩ := cover u old
        exact ⟨t, mem_insert_of_mem ht, hdist⟩
      · have extra := Nat.mul_le_mul_right (g+1) (card_insert_le x C)
        rw [Nat.add_mul, one_mul] at extra
        rw [self x hx]
        omega

theorem fourCenters :
    open Matrix in
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (a : V → ℤ) (g : ℕ),
      0 < g → ∀ x, Walk G A a x x true g → ∀ R : Roads G A a g,
      ∃ C B : Finset V, C ⊆ A ∧ C.card ≤ 4 ∧ B ⊆ A ∧ Odd G B ∧
        ∀ y ∈ B, ∃ z ∈ C, 4 * R.dist z y ≤ g := by
  intro V _ G A a g _ x w R
  obtain ⟨B, sub, walk, C, inside, cover, v, _, cost⟩ := cover_walk R w
  obtain ⟨n, odd⟩ := walk.change 0
  refine ⟨C, B, inside, ?_, sub, ⟨x, n, odd⟩, cover⟩
  by_contra! large
  have lower := Nat.mul_le_mul_right (g+1) (show 5 ≤ C.card from large)
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Distances and parity from shortest walks

For each ordered pair choose a minimum-length walk and record its
parity. Unreachable pairs receive distance g. If two nearby adjacent
vertices had the same parity, joining their chosen walks across that
edge would give a shorter odd closed walk.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open scoped Classical

private theorem shortest {V : Type} (G : Graph V) (A : Finset V)
    (a : V → ℤ) (g : ℕ) (x y : V) :
    ∃ l b, (∀ c n, Walk G A a x y c n → l ≤ n) ∧
      (Walk G A a x y b l ∨ (l = g ∧ ∀ c n, ¬ Walk G A a x y c n)) := by
  by_cases reach : ∃ n c, Walk G A a x y c n
  · obtain ⟨b, path⟩ := Nat.find_spec reach
    exact ⟨_, b, fun c _ h ↦ Nat.find_min' reach ⟨c, h⟩, Or.inl path⟩
  have none (c n) : ¬ Walk G A a x y c n := fun h ↦ reach ⟨n, c, h⟩
  exact ⟨g, false, fun c n h ↦ (none c n h).elim, Or.inr ⟨rfl, none⟩⟩

theorem roadMap :
    open Finset Matrix in
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (a : V → ℤ) (g : ℕ),
      Girth G A a g → Nonempty (Roads G A a g) := by
  intro V _ G A a g girth
  choose dist color lower chosen using shortest G A a g
  refine ⟨dist, color, fun _ _ _ _ h ↦ lower _ _ _ _ h, ?_, ?_⟩
  · intro z _ x hx y hy adj
    have edge := Walk.edge a hx hy adj
    rcases chosen z y with path | ⟨dy, miss⟩
    · exact lower _ _ _ _ (path.append edge.reverse)
    rcases chosen z x with path | ⟨dx, _⟩
    · exact (miss _ _ (path.append edge)).elim
    omega
  intro z _ x hx y hy adj small same
  obtain left | ⟨dx, _⟩ := chosen z x
  · obtain right | ⟨dy, _⟩ := chosen z y
    · have odd := (left.append (Walk.edge a hx hy adj)).append right.reverse
      have parity : (color z x ^^ true ^^ color z y) = true := by
        rw [same]
        cases color z y <;> rfl
      rw [parity] at odd
      have := girth _ _ odd
      omega
    omega
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Removing overlap in a maximum pair of motions -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Motion

open Finset
open scoped Classical

variable {V : Type} {R : Rules V} {P N Q M : Finset V}

theorem forward.union (p : forward R P) (q : forward R Q) : forward R (P ∪ Q) := by
  refine ⟨union_subset p.1 q.1, fun i j e h ↦ ?_⟩
  exact mem_union.mpr ((mem_union.mp h).imp (p.2 i j e) (q.2 i j e))

theorem forward.inter (p : forward R P) (q : forward R Q) : forward R (P ∩ Q) := by
  refine ⟨inter_subset_left.trans p.1, fun i j e h ↦ ?_⟩
  exact mem_inter.mpr ((mem_inter.mp h).imp (p.2 i j e) (q.2 i j e))

theorem pair.union (p : pair R P N) (q : pair R Q M) : pair R (P ∪ Q) (N ∪ M) := by
  refine ⟨p.1.union q.1, ⟨union_subset p.2.1.1 q.2.1.1, ?_⟩, ?_⟩
  · exact fun i j e h ↦ mem_union.mpr ((mem_union.mp h).imp (p.2.1.2 i j e) (q.2.1.2 i j e))
  · exact fun i j e h ↦ mem_union.mpr ((mem_union.mp h).imp (p.2.2 i j e) (q.2.2 i j e))

theorem backward.inter (p : backward R N) (q : backward R M) : backward R (N ∩ M) := by
  refine ⟨inter_subset_left.trans p.1, fun i j e h ↦ ?_⟩
  exact mem_inter.mpr ((mem_inter.mp h).imp (p.2 i j e) (q.2 i j e))

theorem pair.reduce (p : pair R P N) : pair R (P \ N) (N \ P) := by
  refine ⟨⟨sdiff_subset.trans p.1.1, ?_⟩, ⟨sdiff_subset.trans p.2.1.1, ?_⟩, ?_⟩
  · intro i j e hi
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨p.1.2 i j e hp, fun h ↦ hn (p.2.1.2 i j e h)⟩
  · intro i j e hj
    obtain ⟨hn, hp⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨p.2.1.2 i j e hn, fun h ↦ hp (p.1.2 i j e h)⟩
  · intro i j e hi
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨p.2.2 i j e hp, fun h ↦ hn (p.2.2 j i (R.symm e) h)⟩

theorem maximum_pair [Fintype V] (R : Rules V) (a : V → ℤ) :
    ∃ Q M, pair R Q M ∧ Disjoint Q M ∧ ∀ P N, pair R P N →
      (∑ i ∈ P, a i) - (∑ i ∈ N, a i) ≤ (∑ i ∈ Q, a i) - (∑ i ∈ M, a i) := by
  let L := univ.filter fun e : Finset V × Finset V ↦ pair R e.1 e.2
  have empty : pair R ∅ ∅ := by simp [pair, forward, backward]
  have ne : L.Nonempty := ⟨(∅, ∅), mem_filter.mpr ⟨mem_univ _, empty⟩⟩
  obtain ⟨⟨Q,M⟩, mem, opt⟩ := L.exists_max_image
    (fun e ↦ (∑ i ∈ e.1, a i) - (∑ i ∈ e.2, a i)) ne
  have h : pair R Q M := (mem_filter.mp mem).2
  refine ⟨_, _, h.reduce, disjoint_left.mpr fun _ hi hj ↦
    (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1, ?_⟩
  intro P N ok
  refine (opt (P,N) (mem_filter.mpr ⟨mem_univ _, ok⟩)).trans ?_
  have split (U W : Finset V) :
      (∑ i ∈ U \ W, a i) + (∑ i ∈ U ∩ W, a i) = ∑ i ∈ U, a i := by
    have sep : Disjoint (U \ W) (U ∩ W) := disjoint_left.mpr fun _ hu hw ↦
      (mem_sdiff.mp hu).2 (mem_inter.mp hw).2
    have eq : U \ W ∪ U ∩ W = U := by simp
    rw [← sum_union sep, eq]
  have left := split Q M
  have right := split M Q
  rw [inter_comm M Q] at right
  dsimp
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable.Motion

/-! # A bounded set of pins controlling every improving motion -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Motion

open Finset
open scoped Classical
open GroupOptimization.Positive CongruencySubmodular

variable {V H : Type} [Fintype V] [AddCommGroup H] [Fintype H]
    {R : Rules V} {Q M : Finset V}

/-- Within the positive part of a disjoint pair, every forward set is safe. -/
private theorem hit_forward (p : pair R Q M) (sep : Disjoint Q M)
    (a : V → ℤ) (l : V → H)
    (zero : ∀ S, safe R S → ∑ i ∈ S, l i = 0 → ∑ i ∈ S, a i ≤ 0) :
    ∃ T : Finset V, T ⊆ Q ∧ T.card ≤ 12 * (Fintype.card H - 1) ∧
      ∀ S ⊆ Q, forward R S → Disjoint S T → ∑ i ∈ S, a i ≤ 0 := by
  let L := univ.filter fun S ↦ S ⊆ Q ∧ forward R S
  let F := fun S : Finset V ↦ ((∑ i ∈ S, a i : ℤ) : ℝ)
  have mem (S) : S ∈ L ↔ S ⊆ Q ∧ forward R S :=
    ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have ring : RingFamily L := by
    constructor
    · intro S hs U hu
      obtain ⟨s, fs⟩ := (mem S).mp hs
      obtain ⟨u, fu⟩ := (mem U).mp hu
      exact (mem _).mpr ⟨union_subset s u, fs.union fu⟩
    · intro S hs U hu
      obtain ⟨s, fs⟩ := (mem S).mp hs
      exact (mem _).mpr ⟨inter_subset_left.trans s, fs.inter ((mem U).mp hu).2⟩
  have empty : ∅ ∈ L := (mem _).mpr (by simp [forward])
  have sm : Supermodular L F := by
    intro S U _ _
    simp only [Pi.neg_apply, F, ← neg_add, ← Int.cast_add]
    rw [add_comm (∑ i ∈ S ∩ U, a i), sum_union_inter]
  have nonpos (S) (hs : S ∈ L) (hz : ∑ i ∈ S, l i = 0) : F S ≤ 0 := by
    obtain ⟨sub, fs⟩ := (mem S).mp hs
    have ok : safe R S := ⟨fs, fun i j e hi hj ↦
      disjoint_left.mp sep (sub hj) (p.2.2 i j e (sub hi))⟩
    exact Int.cast_nonpos.mpr (zero S ok hz)
  obtain ⟨T, size, hit⟩ := positiveTransversal V H L F l ring empty sm (by simp [F]) nonpos
  refine ⟨T ∩ Q, inter_subset_right, (card_le_card inter_subset_left).trans size, ?_⟩
  intro S sub fs dis
  by_contra! pos
  obtain ⟨i, hi⟩ := hit S ((mem S).mpr ⟨sub, fs⟩) (Int.cast_pos.mpr pos)
  obtain ⟨hs, ht⟩ := mem_inter.mp hi
  exact disjoint_left.mp dis hs (mem_inter.mpr ⟨ht, sub hs⟩)

theorem controls :
    open Matrix in
    ∀ {V H : Type} [Fintype V] [AddCommGroup H] [Fintype H] (R : Rules V) (a : V → ℤ)
      (l : V → H), (∀ N, backward R N → 0 ≤ ∑ i ∈ N, a i) →
      (∀ S, safe R S → ∑ i ∈ S, l i = 0 → ∑ i ∈ S, a i ≤ 0) →
      ∃ T : Finset V, T ⊆ R.changed ∧ T.card ≤ 12 * (Fintype.card H - 1) ∧
        ∀ P N, pair R P N → Disjoint P T → ∑ i ∈ P, a i ≤ ∑ i ∈ N, a i := by
  intro V H _ _ _ R a l nonneg zero
  obtain ⟨Q, M, p, sep, opt⟩ := maximum_pair R a
  obtain ⟨T, sub, size, hit⟩ := hit_forward p sep a l zero
  refine ⟨T, sub.trans p.1.1, size, ?_⟩
  intro P N q dis
  have meet := hit (P ∩ Q) inter_subset_right (q.1.inter p.1)
    (Disjoint.mono_left inter_subset_left dis)
  have cost := nonneg _ (q.2.1.inter p.2.1)
  have join := opt _ _ (q.union p)
  have modsum (U W : Finset V) :
      (∑ i ∈ U ∪ W, a i) + (∑ i ∈ U ∩ W, a i) = (∑ i ∈ U, a i) + ∑ i ∈ W, a i :=
    sum_union_inter
  have pos := modsum P Q
  have neg := modsum N M
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable.Motion

/-! # Simultaneous thresholds of a signed motion

Each layer between successive absolute values uses the same threshold for
both signs. Its signed reward is nonpositive by the bound on pairs.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Motion

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

private theorem threshold_layers (h c : V → ℚ)
    (bound : ∀ t : ℚ, 0 ≤ t → ∑ i ∈ univ.filter (fun i ↦ t < h i), c i ≤ 0)
    (S : Finset V) (b : ℚ) (hb : 0 ≤ b) (mem : ∀ i, i ∈ S ↔ b < h i) :
    ∑ i ∈ S, c i * (h i - b) ≤ 0 := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨j, hj, low⟩ := S.exists_min_image h hs
    have step := (mem j).mp hj
    let U := univ.filter (fun i ↦ h j < h i)
    have tail (i) : i ∈ U ↔ h j < h i := by simp [U]
    have sub : U ⊂ S := by
      refine ⟨fun i hi ↦ (mem i).mpr (step.trans ((tail i).mp hi)), ?_⟩
      exact fun rev ↦ (lt_irrefl _) ((tail j).mp (rev hj))
    have first : ∑ i ∈ S, c i ≤ 0 := by
      have eq : S = univ.filter (fun i ↦ b < h i) := by ext i; simp [mem]
      rw [eq]
      exact bound b hb
    have split : ∑ i ∈ S, c i * (h i - b) =
        (∑ i ∈ S, c i) * (h j - b) + ∑ i ∈ U, c i * (h i - h j) := by
      rw [sum_mul, sum_subset sub.1, ← sum_add_distrib]
      · exact sum_congr rfl (fun i _ ↦ by ring)
      intro i hi out
      rw [(low i hi).antisymm (le_of_not_gt (mt (tail i).mpr out)), sub_self, mul_zero]
    rw [split]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg first (sub_nonneg.mpr step.le))
      (ih U sub (h j) (hb.trans step.le) tail)

theorem thresholds :
    open Matrix in
    ∀ {V : Type} [Fintype V] (R : Rules V) (a : V → ℤ) (T : Finset V),
      (∀ P N, pair R P N → Disjoint P T → ∑ i ∈ P, a i ≤ ∑ i ∈ N, a i) →
      ∀ v, permits R v → (∀ i ∈ T, v i ≤ 0) → ∑ i, (a i : ℚ) * v i ≤ 0 := by
  intro V _ R a T control v ok pins
  let c (i : V) : ℚ := (if 0 < v i then (a i : ℚ) else 0) -
    (if v i < 0 then (a i : ℚ) else 0)
  have bound (t : ℚ) (ht : 0 ≤ t) :
      ∑ i ∈ univ.filter (fun i ↦ t < |v i|), c i ≤ 0 := by
    let S := univ.filter (fun i ↦ t < |v i|)
    let P := S.filter (fun i ↦ 0 < v i)
    let N := S.filter (fun i ↦ v i < 0)
    have pos (i) : i ∈ P ↔ t < v i := by
      simp only [P, S, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h, p⟩ ↦ (abs_of_pos p) ▸ h, fun h ↦
        ⟨h.trans_le (le_abs_self _), ht.trans_lt h⟩⟩
    have neg (i) : i ∈ N ↔ t < -v i := by
      simp only [N, S, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h, n⟩ ↦ (abs_of_neg n) ▸ h, fun h ↦
        ⟨h.trans_le (neg_le_abs _), neg_pos.mp (ht.trans_lt h)⟩⟩
    have sub : S ⊆ R.changed := by
      intro i hi
      by_contra out
      have h := (mem_filter.mp hi).2
      rw [ok.1 i out, abs_zero] at h
      exact ht.not_gt h
    have valid : pair R P N := by
      refine ⟨⟨(filter_subset _ S).trans sub, ?_⟩, ⟨(filter_subset _ S).trans sub, ?_⟩, ?_⟩
      · exact fun i j e hi ↦ (pos j).mpr (((pos i).mp hi).trans_le (ok.2.1 i j e))
      · exact fun i j e hj ↦ (neg i).mpr (((neg j).mp hj).trans_le (neg_le_neg (ok.2.1 i j e)))
      intro i j e hi
      apply (neg j).mpr
      linarith [(pos i).mp hi, ok.2.2 i j e]
    have dis : Disjoint P T := Finset.disjoint_left.mpr fun i hi hT ↦
      (pins i hT).not_gt (ht.trans_lt ((pos i).mp hi))
    simp only [c, sum_sub_distrib, ← sum_filter, sub_nonpos]
    exact_mod_cast control P N valid dis
  let S := univ.filter (fun i ↦ 0 < |v i|)
  have mem (i) : i ∈ S ↔ 0 < |v i| := by simp [S]
  have layers := threshold_layers (fun i ↦ |v i|) c bound S 0 le_rfl mem
  rw [sum_subset (subset_univ S)] at layers
  · refine le_of_eq_of_le (sum_congr rfl fun i _ ↦ ?_) layers
    rcases lt_trichotomy (v i) 0 with n | z | p
    · simp [c, n, n.not_gt, abs_of_neg n]
    · simp [c, z]
    simp [c, p, p.not_gt, abs_of_pos p]
  intro i _ out
  have z := (le_of_not_gt (mt (mem i).mpr out)).antisymm (abs_nonneg (v i))
  rw [z, sub_zero, mul_zero]

end GroupOptimization.DeltaModularIP.Shared.Stable.Motion
