import GroupOptimization.DeltaModularIP.Shared.FiniteLP.OptionalLP
import GroupOptimization.DeltaModularIP.Shared.Stable.OddWalks
import GroupOptimization.Graphic.Grid
import GroupOptimization.Graphic.GridProgram
import GroupOptimization.GroupConstrainedIP.OrderedEquations
import GroupOptimization.LP.Product
import GroupOptimization.Minimization.Masks
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Relation
import TrimodularIP.SearchCode.Binary

/-! # A compact linear program for certificates of low odd-walk loss -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

/-- Parity of a walk starting at a given root. -/
abbrev Node (V : Type) := V × Bool

variable {V : Type}

def arc (G : Graph V) (A : Finset V) (u v : Node V) : Prop :=
  u.1 ∈ A ∧ v.1 ∈ A ∧ G.adj u.1 v.1 ∧ u.2 ≠ v.2

abbrev Row (V : Type) := V ⊕ (V × Node V × Node V)
abbrev Col (V : Type) := V ⊕ (V × Node V)

namespace WalkLP

def unit {T : Type} (x y : T) : ℤ := if x = y then 1 else 0

def entries (G : Graph V) (A : Finset V) : Row V → Col V → ℤ
  | .inl _, .inl _ => 0
  | .inl z, .inr w => unit (z,(z,true)) w - unit (z,(z,false)) w
  | .inr (_,u,v), .inl x =>
      if arc G A u v then -(unit u.1 x + unit v.1 x) else 0
  | .inr (z,u,v), .inr w =>
      if arc G A u v then unit (z,u) w - unit (z,v) w else 0

/-- Each root contributes a difference of at least two between
its two copies. An arc costs the sum of its endpoint prices. -/
def model (G : Graph V) (A : Finset V) (w : V → ℤ) : FiniteLP.Problem (Row V) (Col V) where
  A := Matrix.of (entries G A)
  b := Sum.elim (fun _ ↦ -2) (fun _ ↦ 0)
  c := Sum.elim (fun x ↦ -w x) (fun _ ↦ 0)

abbrev Solution (V : Type) := FiniteLP.Witness (Row V) (Col V)

def fares (Z : Solution V) (x : V) := Z.x (.inl x)

def amount (Z : Solution V) (z : V) := Z.y (.inl z)

def traffic (G : Graph V) (A : Finset V) (Z : Solution V) (z : V) (u v : Node V) :=
  if arc G A u v then Z.y (.inr (z,u,v)) else 0

end WalkLP

variable [Fintype V]

def Supported (G : Graph V) (A : Finset V) (w : V → ℤ) : Prop :=
  ∃ μ, Loads G A μ ∧ ∀ x, mass μ x = w x

def Flow (f : Node V → Node V → ℤ) (z : V) (k : ℤ) : Prop :=
  0 ≤ k ∧ (∀ u v, 0 ≤ f u v) ∧ ∀ u,
    ∑ v, (f u v - f v u) = (if u = (z,false) then k else 0) - (if u = (z,true) then k else 0)

def Capacity (f : V → Node V → Node V → ℤ) (x : V) : ℤ :=
  ∑ z, ∑ b, ∑ v, (f z (x,b) v + f z v (x,b))

open WalkLP

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Presenting finite vertex and edge sets on the integer machine -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

open GroupSFM.Machine

structure Numbering (W : Type) where
  n : ℕ
  e : Fin n ≃ W

namespace Numbering

variable {W T : Type} (L : Numbering W)

def fin (m : ℕ) : Numbering (Fin m) := ⟨m,Equiv.refl _⟩

def binary : Numbering Bool := ⟨2,finTwoEquiv⟩

def prod (R : Numbering T) : Numbering (W × T) :=
  ⟨L.n * R.n,finProdFinEquiv.symm.trans (Equiv.prodCongr L.e R.e)⟩

def sum (R : Numbering T) : Numbering (W ⊕ T) :=
  ⟨L.n + R.n,finSumFinEquiv.symm.trans (Equiv.sumCongr L.e R.e)⟩

def node : Numbering (Node W) := L.prod binary

def key (x : W) := Value.idx (L.e.symm x).val

def table (f : W → Value) := Value.vec L.n fun i ↦ f (L.e i)

def bits (S : Finset W) := L.table fun x ↦ .bit (decide (x ∈ S))

def edges (D : Finset (W × W)) := L.table fun x ↦ L.table fun y ↦ .bit (decide ((x,y) ∈ D))

def graph (G : Graph W) := L.table fun x ↦ L.table fun y ↦ .bit (decide (G.adj x y))

def weights (w : W → ℤ) := Value.integerVector (fun i ↦ w (L.e i))

def loads (f : W → W → ℤ) := Value.integerMatrix (Matrix.of fun i j ↦ f (L.e i) (L.e j))

end Numbering

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # An interface for branching on a graph of bounded odd-cycle packing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

open GroupSFM.Machine GroupConstrainedIP

structure Cut (V : Type) where
  ready : Prop
  block : Finset V
  chosen : Finset V

variable {V : Type} {m : ℕ}

def Cut.encode (L : Numbering V) (a : Cut V) :=
  Value.pair (.bit (decide a.ready)) (.pair (L.bits a.block) (L.bits a.chosen))

def offers (L : Numbering V) (a : Fin m → Cut V) :=
  Value.vec m fun j ↦ (a j).encode L

def deficit (w : V → ℤ) (A S : Finset V) := (∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x

def near (G : Graph V) (A : Finset V) (w : V → ℤ) (S : Finset V) :=
  ∀ U ⊆ A, Independent G U → deficit w A S ≤ 3 * deficit w A U

/-- A list for the current region. In a later recursion the target set
may belong to a larger graph. Profit is zero outside the region. -/
structure Shortlist (G : Graph V) (A : Finset V) (w : V → ℤ) (a : Fin m → Cut V) : Prop where
  sound : ∀ j, (a j).ready → (a j).block ⊆ A ∧ Odd G (a j).block ∧ (a j).chosen ⊆ (a j).block
  upper : ∀ S, Independent G S → 0 ≤ deficit w A S
  empty : (¬ ∃ j, (a j).ready) → ∃ S ⊆ A, Independent G S ∧ deficit w A S = 0
  covers : (∃ j, (a j).ready) → ∀ S, Independent G S → near G A w S →
    ∃ j, (a j).ready ∧ (a j).chosen = S ∩ (a j).block

variable {n : ℕ}

def input (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ) : Value :=
  let L := Numbering.fin n
  .pair (.pair (.idx 1) (.rat 1)) (.pair (L.graph G) (.pair (L.bits A) (L.weights w)))

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Breaking ties between subsets by their binary digits -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset

def tilt {n : ℕ} (w : Fin n → ℤ) (i : Fin n) : ℤ :=
  2^n * w i + 2^i.val

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # The width-one case of Paper II's digit perturbation -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix GroupConstrainedIP GroupConstrainedIP.Stages
open GroupConstrainedIP.orderedEquations_aux_search (Width uniqueCost)

variable {n : ℕ}

private def digit (S : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ S then 1 else 0

private theorem binary_width : Width (Set.range (digit (n := n))) 1 := by
  rintro _ ⟨S,rfl⟩ _ ⟨T,rfl⟩ j
  unfold digit
  split <;> split <;> decide

private theorem digit_sum (w : Fin n → ℤ) (S : Finset (Fin n)) :
    rowMap w (digit S) = ∑ i ∈ S, w i := by
  simp [evaluate_int, dotProduct, digit, mul_ite]

private theorem tilted_sum (w : Fin n → ℤ) (S : Finset (Fin n)) :
    rowMap (uniqueCost 1 w) (digit S) = ∑ i ∈ S, tilt w i := by
  rw [digit_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [uniqueCost, orderedEquations_aux_search.tilt, orderedEquations_aux_search.digits, tilt]

theorem perturbWeights :
    ∀ {n : ℕ} (w : Fin n → ℤ) (S T : Finset (Fin n)),
      ((∑ i ∈ S, tilt w i) = (∑ i ∈ T, tilt w i) → S = T) ∧
      ((∑ i ∈ S, w i) < (∑ i ∈ T, w i) → (∑ i ∈ S, tilt w i) < ∑ i ∈ T, tilt w i) := by
  intro n w S T
  have hs := Set.mem_range_self (f := digit) S
  have ht := Set.mem_range_self (f := digit) T
  rw [← tilted_sum, ← tilted_sum, ← digit_sum, ← digit_sum]
  refine ⟨fun eq ↦ ?_,binary_width.strict hs ht⟩
  have same := binary_width.injective w hs ht eq
  ext i
  have hi := congrFun same i
  by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp_all [digit]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Computing the perturbed weights in rational registers -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open GroupSFM.Machine

theorem tiltCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).weights (tilt (w i))) := by
  change SP E (fun i ↦ Value.integerVector (w i)) at weights
  change SP E (fun i ↦ Value.integerVector (tilt (w i)))
  have two : SP E (fun _ ↦ .rat 2) :=
    ((Run.oneQ E).addQ (Run.oneQ E)).congr fun _ ↦ by norm_num
  have scale := two.powQ weights.len
  refine weights.len.vector fun _ l j ↦ ?_
  have high := (scale.pull l).mulQ ((weights.pull l).entry j)
  exact (high.addQ ((two.pull l).powQ j)).congr fun _ ↦ by simp [tilt]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # A separating objective on the doubled box -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

namespace Box

variable {n : ℕ}

def base (k : ℕ) : ℤ := 4 * (k : ℤ) + 3

def tilt (k : ℕ) (w : Fin n → ℤ) (i : Fin n) :=
  base k ^ n * w i + base k ^ i.val

def restricts (k : ℕ) (x : Fin n → ℤ) := ∀ i, |x i| ≤ 2 * (k : ℤ)

def separates (k : ℕ) (w : Fin n → ℤ) :=
  ∀ x y : Fin n → ℤ, restricts k x → restricts k y → w ⬝ᵥ x = w ⬝ᵥ y → x = y

end Box

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # A separating weight for the doubled grid

The coordinate differences have magnitude at most four times the
radius. Use the width lemma of Paper II with two extra units of slack,
so that its radix agrees with the one used for the box.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Box

open Matrix GroupConstrainedIP GroupConstrainedIP.Stages GroupSFM.Machine
open GroupConstrainedIP.orderedEquations_aux_search (Width uniqueCost)

private theorem gridWidth (n k : ℕ) :
    Width {x : Fin n → ℤ | restricts k x} (4 * k + 2) := by
  intro x hx y hy j
  have a := abs_le.mp (hx j)
  have b := abs_le.mp (hy j)
  rw [abs_le]
  omega

private theorem asDigits {n : ℕ} (k : ℕ) (w : Fin n → ℤ) :
    tilt k w = uniqueCost (4 * k + 2) w := by
  have radix : base k = ((4 * k + 2 : ℕ) : ℤ) + 1 := by unfold base; omega
  funext j
  simp [tilt, radix, uniqueCost, orderedEquations_aux_search.tilt,
    orderedEquations_aux_search.digits]

theorem gridDigits :
    open Finset in
    open scoped Classical in
    ∀ {n : ℕ} (k : ℕ) (w : Fin n → ℤ), separates k (tilt k w) ∧
      ∀ x y, restricts k x → restricts k y → w ⬝ᵥ x < w ⬝ᵥ y →
        tilt k w ⬝ᵥ x < tilt k w ⬝ᵥ y := by
  intro n k w
  rw [asDigits]
  constructor
  · intro x y hx hy h
    apply (gridWidth n k).injective w hx hy
    simpa only [evaluate_int] using h
  intro x y hx hy h
  simpa only [evaluate_int] using (gridWidth n k).strict (c := w) hx hy
    (by simpa only [evaluate_int] using h)

theorem tiltCode {Ω : Type} {E : Env Ω} {n k : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    (size : SP E (fun i ↦ .idx (k i)))
    (data : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (tilt (k i) (w i))) := by
  have radix : SP E (fun i ↦ .rat (base (k i))) :=
    (((Run.const E 4).mul size).add (Run.const E 3)).castQ.congr fun _ ↦ by simp [base]
  have scale := radix.powQ data.len
  refine data.len.vector fun _ l j ↦ ?_
  have high := (scale.pull l).mulQ ((data.pull l).entry j)
  exact (high.addQ ((radix.pull l).powQ j)).congr fun _ ↦ by simp [tilt]

end GroupOptimization.DeltaModularIP.Shared.Stable.Box

/-! # Concatenating and flattening numbered tables

The order on a product agrees with the row-major order of the grid routine.
For a sum, all left entries precede the right entries.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.NumberLP

open GroupSFM.Machine

variable {Ω : Type} {E : Env Ω} {I J : Ω → Type}
  (L : ∀ i, Numbering (I i)) (R : ∀ i, Numbering (J i))

theorem sumTable (f : ∀ i, I i ⊕ J i → Value)
    (left : SP E (fun i ↦ (L i).table fun u ↦ f i (.inl u)))
    (right : SP E (fun i ↦ (R i).table fun u ↦ f i (.inr u))) :
    SP E (fun i ↦ ((L i).sum (R i)).table (f i)) := by
  refine (left.appendArray right).congr fun i ↦ congrArg (Value.vec _) ?_
  funext k
  have eqn (a : Fin (L i).n ⊕ Fin (R i).n) :=
    congrArg (fun t ↦ f i (Equiv.sumCongr (L i).e (R i).e t))
      (finSumFinEquiv.symm_apply_apply a).symm
  induction k using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact eqn (.inl j)
  | right j =>
    rw [Fin.append_right]
    exact eqn (.inr j)

theorem prodTable (f : ∀ i, I i × J i → Value)
    (size : SP E (fun i ↦ .idx (R i).n))
    (grid : SP E (fun i ↦ (L i).table fun u ↦ (R i).table fun v ↦ f i (u,v))) :
    SP E (fun i ↦ ((L i).prod (R i)).table (f i)) :=
  grid.gridBlock size

end GroupOptimization.DeltaModularIP.Shared.Stable.NumberLP

/-! # Calling the integer LP routine on numbered rows and columns

The right-hand side and objective give separate bounds on both dimensions,
including when an empty matrix would hide the column count.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.NumberLP

open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Program TrimodularIP.Margin

theorem solve {Ω : Type} {src : Ω → Value} {I J : Ω → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    (L : ∀ i, Numbering (I i)) (R : ∀ i, Numbering (J i))
    (P : ∀ i, FiniteLP.Problem (I i) (J i)) (B : ℕ)
    (arg : Binary src (fun i ↦ ((P i).reindex (L i).e (R i).e).input))
    (small : ∀ i, (P i).Small B) (ok : ∀ i, (P i).Ok) :
    ∃ Z : ∀ i, FiniteLP.Witness (I i) (J i), (∀ i, (P i).Cert (Z i)) ∧
      Binary src (fun i ↦ Value.pair (.pair (.rat (Z i).p) ((R i).weights (Z i).x))
        (.pair (.rat (Z i).q) ((L i).weights (Z i).y))) := by
  obtain ⟨q,d,e,run⟩ := FiniteLP.program B
  have dim := (indexBound arg.snd.snd.fst.len).add (indexBound arg.snd.snd.snd.len)
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := d) (e := e) arg dim fun i ↦
    run ((P i).reindex (L i).e (R i).e) (fun r c ↦ small i ((L i).e r) ((R i).e c))
      ((ok i).reindex (L i).e (R i).e)
  choose z cert he using reply
  refine ⟨fun i ↦ (z i).reindex (L i).e (R i).e,
    fun i ↦ FiniteLP.Problem.unindex _ _ (cert i), actCongr code ?_⟩
  intro i
  simp [he, FiniteLP.Witness.output, FiniteLP.Witness.reindex, Numbering.weights]

end GroupOptimization.DeltaModularIP.Shared.Stable.NumberLP

/-! # Minimal sets of arcs carrying a unit of flow -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {W : Type}

def CanReach (D : Finset (W × W)) (s t : W) : Prop :=
  Relation.ReflTransGen (fun u v ↦ (u,v) ∈ D) s t

def Thin (D : Finset (W × W)) (s t : W) : Prop :=
  CanReach D s t ∧ ∀ e ∈ D, ¬ CanReach (D.erase e) s t

def pulse (D : Finset (W × W)) (u v : W) : ℤ :=
  if (u,v) ∈ D then 1 else 0

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Every indispensable arc has a reachable tail and leads to the target -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {W : Type} {D E : Finset (W × W)} {s t u v : W}

theorem CanReach.mono (h : CanReach D s t) (sub : D ⊆ E) : CanReach E s t := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact .tail ih (sub edge)

/-- Stop at the first occurrence of the specified arc, if any. -/
private theorem first_use (h : CanReach D s t) (u v : W) :
    CanReach (D.erase (u,v)) s t ∨
      CanReach (D.erase (u,v)) s u ∧ CanReach D v t := by
  induction h with
  | refl => exact .inl .refl
  | @tail a b _ edge ih =>
    rcases ih with avoid | ⟨before, after⟩
    · by_cases eq : (a,b) = (u,v)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact .inr ⟨avoid, .refl⟩
      exact .inl (.tail avoid (mem_erase.mpr ⟨eq, edge⟩))
    exact .inr ⟨before, .tail after edge⟩

theorem thinEnds :
    ∀ {W : Type} {D : Finset (W × W)} {s t : W}, Thin D s t →
      ∀ u v, (u,v) ∈ D → CanReach D s u ∧ CanReach D v t := by
  intro W D s t thin u v edge
  obtain ⟨before, after⟩ := (first_use thin.1 u v).resolve_left (thin.2 _ edge)
  exact ⟨before.mono (erase_subset _ _), after⟩

theorem Thin.dropLast (h : Thin D s t) (edge : (u,t) ∈ D) :
    Thin (D.erase (u,t)) s u := by
  have use := (first_use h.1 u t).resolve_left (h.2 _ edge)
  refine ⟨use.1, ?_⟩
  intro e he path
  obtain ⟨ne, mem⟩ := mem_erase.mp he
  have sub : (D.erase (u,t)).erase e ⊆ D.erase e :=
    fun _ m ↦ mem_erase.mpr ⟨(mem_erase.mp m).1, (mem_erase.mp (mem_erase.mp m).2).2⟩
  exact h.2 e mem (.tail (path.mono sub) (mem_erase.mpr ⟨ne.symm, edge⟩))

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # A minimal set of arcs carries exactly one unit -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {W : Type} {D : Finset (W × W)} {s t x y : W}

private theorem last_arc (h : CanReach D s t) : s = t ∨ ∃ x, (x,t) ∈ D := by
  cases h with
  | refl => exact .inl rfl
  | tail _ edge => exact .inr ⟨_, edge⟩

private theorem pulse_erase (edge : (x,y) ∈ D) (u v : W) :
    pulse D u v = pulse (D.erase (x,y)) u v + if u = x ∧ v = y then 1 else 0 := by
  by_cases hu : u = x
  · subst u
    by_cases hv : v = y
    · subst v
      simp [pulse, edge]
    simp [pulse, hv]
  simp [pulse, hu]

private theorem divergence [Fintype W] (edge : (x,y) ∈ D) (u : W) :
    ∑ v, (pulse D u v - pulse D v u) =
      (∑ v, (pulse (D.erase (x,y)) u v - pulse (D.erase (x,y)) v u)) +
      (if u = x then 1 else 0) - (if u = y then 1 else 0) := by
  have out : (∑ v, if u = x ∧ v = y then (1 : ℤ) else 0) = if u = x then 1 else 0 := by
    by_cases h : u = x <;> simp [h]
  have incoming : (∑ v, if v = x ∧ u = y then (1 : ℤ) else 0) = if u = y then 1 else 0 := by
    by_cases h : u = y <;> simp [h]
  simp only [pulse_erase edge, sum_sub_distrib, sum_add_distrib, out, incoming]
  omega

theorem thinPulse :
    ∀ {W : Type} [Fintype W] {D : Finset (W × W)} {s t : W}, Thin D s t →
      ∀ u, ∑ v, (pulse D u v - pulse D v u) =
        (if u = s then 1 else 0) - (if u = t then 1 else 0) := by
  intro W _ D s t h u
  induction D using Finset.strongInductionOn generalizing t with
  | _ D ih =>
    rcases last_arc h.1 with rfl | ⟨x, edge⟩
    · have empty : D = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ h.2 e he .refl
      simp [empty, pulse]
    rw [divergence edge, ih _ (erase_ssubset edge) (h.dropLast edge)]
    omega

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Reachability and sparsifying the support of a directed path -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

variable {W : Type} [Fintype W]

def visit (D : Finset (W × W)) (s : W) : ℕ → Finset W
  | 0 => {s}
  | k+1 =>
    let R := visit D s k
    univ.filter fun v ↦ v ∈ R ∨ ∃ u ∈ R, (u,v) ∈ D

/-- Try deleting each arc in a fixed enumeration. -/
def prune (L : Numbering W) (D : Finset (W × W)) (s t : W) : ℕ → Finset (W × W)
  | 0 => D
  | k+1 =>
    let F := prune L D s t k
    if h : k < (L.prod L).n then
      let B := F.erase ((L.prod L).e ⟨k,h⟩)
      if CanReach B s t then B else F
    else F

def route (L : Numbering W) (D : Finset (W × W)) (s t : W) :=
  prune L D s t (L.prod L).n

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # The reachable set stabilizes within the number of vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {W : Type} [Fintype W] {D : Finset (W × W)} {s t : W} {k : ℕ}

private theorem visit_next (h : t ∈ visit D s k) : t ∈ visit D s (k+1) :=
  mem_filter.mpr ⟨mem_univ _, .inl h⟩

private theorem visit_sound (h : t ∈ visit D s k) : CanReach D s t := by
  induction k generalizing t with
  | zero =>
    have eq : t = s := mem_singleton.mp h
    rw [eq]
    exact .refl
  | succ k ih =>
    rw [visit] at h
    rcases (mem_filter.mp h).2 with old | ⟨u, hu, edge⟩
    · exact ih old
    exact .tail (ih hu) edge

private theorem visit_growth (path : CanReach D s t) (miss : t ∉ visit D s k) :
    k+1 ≤ (visit D s k).card := by
  induction k with
  | zero => simp [visit]
  | succ k ih =>
    have strict : visit D s k ⊂ visit D s (k+1) := by
      refine ⟨fun _ h ↦ visit_next h, fun back ↦ miss ?_⟩
      have start : s ∈ visit D s (k+1) := by
        have base : s ∈ visit D s 0 := mem_singleton_self _
        exact (monotone_nat_of_le_succ (f := visit D s) (fun _ _ h ↦ visit_next h)
          (Nat.zero_le _) base)
      clear miss ih
      induction path with
      | refl => exact start
      | tail _ edge prev =>
        rw [visit]
        exact mem_filter.mpr ⟨mem_univ _, .inr ⟨_, back prev, edge⟩⟩
    exact Nat.succ_le_of_lt ((ih (fun h ↦ miss (visit_next h))).trans_lt (card_lt_card strict))

theorem visitAll :
    open Matrix in
    ∀ {W : Type} [Fintype W] (L : Numbering W) (D : Finset (W × W)) (s t : W),
      t ∈ visit D s L.n ↔ CanReach D s t := by
  intro W _ L D s t
  refine ⟨visit_sound, fun path ↦ ?_⟩
  by_contra miss
  have bound := (visit_growth path miss).trans (card_le_univ _)
  rw [← Fintype.card_congr L.e, Fintype.card_fin] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Reachability by a counted loop over a dense bit vector -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Numbering

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {W : Ω → Type} [∀ i, Fintype (W i)]
    {L : ∀ i, Numbering (W i)} {D : ∀ i, Finset (W i × W i)} {s t : ∀ i, W i}

private theorem expandCode {R : ∀ i, Finset (W i)}
    (data : SP E (fun i ↦ (L i).edges (D i))) (seen : SP E (fun i ↦ (L i).bits (R i))) :
    SP E (fun i ↦ (L i).bits (univ.filter fun v ↦ v ∈ R i ∨ ∃ u ∈ R i, (u,v) ∈ D i)) := by
  unfold bits table at seen ⊢
  unfold edges table at data
  refine seen.len.vec fun _ l hv ↦ ?_
  have old := (seen.pull l).get (i := fun i ↦ i.2) hv
  have step := (seen.len.pull l).any
    (R := fun i j ↦ (L i.1).e j ∈ R i.1 ∧ ((L i.1).e j,(L i.1).e i.2) ∈ D i.1) ?_
  · refine (old.disj step).iff fun i ↦ ?_
    rw [mem_filter, and_iff_right (mem_univ _)]
    apply or_congr_right
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨_, hj⟩
    · rintro ⟨u, hu⟩
      obtain ⟨j, rfl⟩ := (L i.1).e.surjective u
      exact ⟨j, hu⟩
  · intro F r hu
    have prev := (seen.pull (r.trans l)).get (i := fun i ↦ i.2) hu
    have row := (data.pull (r.trans l)).get (i := fun i ↦ i.2) hu
    exact prev.conj (row.get (i := fun i ↦ i.1.2) (hv.pull r))

theorem visitCode (edges : SP E (fun i ↦ (L i).edges (D i)))
    (first : SP E (fun i ↦ (L i).key (s i))) :
    SP E (fun i ↦ (L i).bits (visit (D i) (s i) (L i).n)) := by
  let state := fun i k ↦ (L i).bits (visit (D i) (s i) k)
  have size : SP E (fun i ↦ .idx (L i).n) := edges.len
  have init : SP E (fun i ↦ state i 0) := by
    unfold state bits table
    refine size.vec fun _ l hi ↦ ?_
    unfold key at first
    refine (hi.eqFin (first.pull l)).iff fun i ↦ ?_
    simp [visit, Equiv.eq_symm_apply]
  have store : Storage E (fun i ↦ (L i).n) state (fun _ _ _ ↦ True) := by
    constructor <;> simp [state, bits, table, Value.words, Value.width]
    · have n := size.idx_time
      exact (((n.add n).add (.const 1)).pull Sigma.fst)
    · exact (GroupSFM.Machine.Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  refine size.fold init store fun F l _ seen ↦ ?_
  exact expandCode (E := F) (L := fun i ↦ L i.1) (D := fun i ↦ D i.1)
    (R := fun i ↦ visit (D i.1) (s i.1) i.2.val) (edges.pull l) seen

theorem canReachCode (edges : SP E (fun i ↦ (L i).edges (D i)))
    (first : SP E (fun i ↦ (L i).key (s i))) (last : SP E (fun i ↦ (L i).key (t i))) :
    SP E (fun i ↦ .bit (decide (CanReach (D i) (s i) (t i)))) := by
  have seen := visitCode edges first
  unfold bits table at seen
  refine (seen.get (i := fun i ↦ (L i).e.symm (t i)) last).iff fun i ↦ ?_
  rw [Equiv.apply_symm_apply, visitAll]

end GroupOptimization.DeltaModularIP.Shared.Stable.Numbering

/-! # One scan eliminates all dispensable arcs -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W)

private theorem decreasing : Antitone (prune L D s t) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [prune]
  dsimp only
  split
  · split
    · exact erase_subset _ _
    exact le_rfl
  exact le_rfl

private theorem retained (path : CanReach D s t) (k : ℕ) :
    CanReach (prune L D s t k) s t := by
  induction k with
  | zero => exact path
  | succ k ih =>
    rw [prune]
    dsimp only
    split
    · split
      · assumption
      exact ih
    exact ih

theorem thinRoute :
    open Matrix in
    ∀ {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W), CanReach D s t →
      route L D s t ⊆ D ∧ Thin (route L D s t) s t := by
  intro W L D s t path
  unfold route
  refine ⟨decreasing L D s t (Nat.zero_le _), retained L D s t path _, ?_⟩
  intro e mem avoid
  obtain ⟨i, rfl⟩ := (L.prod L).e.surjective e
  have next := decreasing L D s t i.isLt mem
  have early : CanReach ((prune L D s t i.val).erase ((L.prod L).e i)) s t := by
    apply avoid.mono
    intro a ha
    obtain ⟨ne, ma⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨ne, decreasing L D s t i.isLt.le ma⟩
  change (L.prod L).e i ∈ prune L D s t (i.val + 1) at next
  rw [prune] at next
  simp [i.isLt, early] at next

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Testing each edge deletion by the reachability program -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Numbering

open Finset GroupSFM.Machine
open scoped Classical

private theorem prod_e {T : Type} (M : Numbering T) (j : Fin (M.n * M.n)) :
    (M.prod M).e j =
      (M.e (Graphic.Grid.row j), M.e (finProdFinEquiv.symm j).2) := rfl

variable {Ω : Type} {E : Env Ω} {W : Ω → Type} [∀ i, Fintype (W i)]
    {L : ∀ i, Numbering (W i)} {D : ∀ i, Finset (W i × W i)} {s t : ∀ i, W i}

omit [∀ i, Fintype (W i)] in
private theorem eraseCode {j : ∀ i, Fin ((L i).n * (L i).n)}
    (data : SP E (fun i ↦ (L i).edges (D i))) (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ (L i).edges ((D i).erase (((L i).prod (L i)).e (j i)))) := by
  unfold edges table at data ⊢
  have row := data.len.gridRow data.len idx
  have col := data.len.unpackVertex data.len idx
  refine data.len.vec fun _ l hu ↦ (data.len.pull l).vec fun _ r hv ↦ ?_
  have same := ((hu.pull r).eqFin (row.pull (r.trans l))).conj (hv.eqFin (col.pull (r.trans l)))
  have line := (data.pull (r.trans l)).get (i := fun i ↦ i.1.2) (hu.pull r)
  have edge := line.get (i := fun i ↦ i.2) hv
  refine (same.neg.conj edge).iff fun i ↦ ?_
  rw [mem_erase, prod_e]
  simp

theorem routeCode (edges : SP E (fun i ↦ (L i).edges (D i)))
    (first : SP E (fun i ↦ (L i).key (s i))) (last : SP E (fun i ↦ (L i).key (t i))) :
    SP E (fun i ↦ (L i).edges (route (L i) (D i) (s i) (t i))) := by
  let state := fun i k ↦ (L i).edges (prune (L i) (D i) (s i) (t i) k)
  let count := fun i ↦ (L i).n * (L i).n
  have size : SP E (fun i ↦ .idx (count i)) := edges.len.mul edges.len
  have store : Storage E count state (fun _ _ _ ↦ True) := by
    constructor <;> simp [state, Numbering.edges, table, Value.words, Value.width]
    · have n := edges.len.idx_time
      exact ((((n.mul ((n.add n).add (.const 1))).add n).add (.const 1)).pull Sigma.fst)
    · exact (GroupSFM.Machine.Small.const 0).mono fun _ ↦
        Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl
  refine size.fold edges store fun F l idx current ↦ ?_
  let old := fun i : Steps count ↦ prune (L i.1) (D i.1) (s i.1) (t i.1) i.2.val
  have cut := eraseCode (E := F) (L := fun i ↦ L i.1) (D := old) (j := fun i ↦ i.2)
    current idx
  have test := canReachCode cut (first.pull l) (last.pull l)
  refine (test.ite cut current).congr fun i ↦ ?_
  have valid : i.2.val < ((L i.1).prod (L i.1)).n := i.2.isLt
  simp only [state, prune, dite_eq_left valid, old]
  split
  · next h => exact congrArg (L i.1).edges (ite_eq_left h).symm
  · next h => exact congrArg (L i.1).edges (ite_eq_right h).symm

end GroupOptimization.DeltaModularIP.Shared.Stable.Numbering

/-! # Collecting the two endpoint contributions of every arc -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

private theorem incoming (c : V → ℤ) (f : V → V → ℤ) :
    ∑ i, ∑ j, c j * f i j = ∑ i, ∑ j, c i * f j i := by
  rw [sum_comm]

theorem net_sum (c : V → ℤ) (f : V → V → ℤ) :
    ∑ i, ∑ j, (c i - c j) * f i j = ∑ i, c i * ∑ j, (f i j - f j i) := by
  simp only [sub_mul, mul_sum, mul_sub, sum_sub_distrib]
  rw [incoming c f]

theorem incident_sum (c : V → ℤ) (f : V → V → ℤ) :
    ∑ i, ∑ j, (c i + c j) * f i j = ∑ i, c i * ∑ j, (f i j + f j i) := by
  simp only [add_mul, mul_sum, mul_add, sum_add_distrib]
  rw [incoming c f]

theorem node_sum (x : V) (f : Node V → ℤ) :
    ∑ u : Node V, unit u.1 x * f u = ∑ b, f (x,b) := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum]
  simp [unit, ite_mul]

theorem pair_sum (z : V) (u : Node V) (f : V → Node V → ℤ) :
    ∑ i, ∑ v, unit (i,v) (z,u) * f i v = f z u := by
  have eval : ∑ w : V × Node V, unit w (z,u) * f w.1 w.2 = f z u := by
    simp [unit, ite_mul]
  rw [Fintype.sum_prod_type] at eval
  exact eval

theorem root_sum (z : V) (u : Node V) (b : Bool) (p : V → ℤ) :
    ∑ i, unit (i,(i,b)) (z,u) * p i = if u = (z,b) then p z else 0 := by
  rw [sum_eq_single z]
  · simp [unit, ite_mul, eq_comm]
  · intro i _ hi
    simp [unit, hi]
  · simp

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

/-! # The two types of columns of the walk LP -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Matrix Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V)

theorem node_column (z : V) (u : Node V) :
    ((model G A w).Aᵀ *ᵥ Z.y) (.inr (z,u)) =
      ((if u = (z,true) then amount Z z else 0) - (if u = (z,false) then amount Z z else 0)) +
        ∑ v, (traffic G A Z z u v - traffic G A Z z v u) := by
  simp only [model, mulVec, dotProduct, transpose_apply, of_apply]
  rw [Fintype.sum_sum_type]
  congr 1
  · simp only [entries, sub_mul, sum_sub_distrib]
    exact congrArg₂ (· - ·) (root_sum z u true (amount Z)) (root_sum z u false (amount Z))
  · let f (i : V) (v : Node V) := ∑ s, (traffic G A Z i v s - traffic G A Z i s v)
    change _ = f z u
    rw [Fintype.sum_prod_type, ← pair_sum z u f]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (net_sum (fun v ↦ unit (i,v) (z,u)) (traffic G A Z i))
    refine sum_congr rfl fun v _ ↦ sum_congr rfl fun s _ ↦ ?_
    by_cases edge : arc G A v s <;> simp [entries, traffic, edge]

theorem price_column (x : V) :
    ((model G A w).Aᵀ *ᵥ Z.y) (.inl x) = -Capacity (traffic G A Z) x := by
  simp only [model, mulVec, dotProduct, transpose_apply, of_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Capacity, ← sum_neg_distrib]
  simp only [entries, zero_mul, sum_const_zero, zero_add]
  refine sum_congr rfl fun i _ ↦ ?_
  let f (v : Node V) := ∑ s, (traffic G A Z i v s + traffic G A Z i s v)
  change _ = -∑ b, f (x,b)
  rw [Fintype.sum_prod_type, ← node_sum x f]
  have inc := incident_sum (fun v : Node V ↦ unit v.1 x) (traffic G A Z i)
  refine Eq.trans ?_ (congrArg Neg.neg inc)
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun s _ ↦ ?_
  by_cases edge : arc G A v s
  · simp only [traffic, ite_eq_left edge, neg_mul]
  · simp [traffic, edge]

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

/-! # Routing the dual certificate on the two parity layers -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Matrix Finset WalkLP
open scoped Classical

theorem routed :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
      (model G A w).Cert Z →
        (∀ z, Flow (traffic G A Z z) z (amount Z z)) ∧
        (∀ x, Capacity (traffic G A Z) x = (Z.q : ℤ) * w x) ∧
        (Z.q : ℤ) * (w ⬝ᵥ fares Z) = 2 * Z.p * ∑ z, amount Z z := by
  intro V _ G A w Z cert
  refine ⟨?_, ?_, ?_⟩
  · intro z
    refine ⟨cert.nonneg (.inl z), ?_, ?_⟩
    · intro u v
      unfold traffic
      split
      · exact cert.nonneg (.inr (z,u,v))
      · exact le_rfl
    · intro u
      have eq := congrFun cert.dual (.inr (z,u))
      rw [node_column] at eq
      simp only [model, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, mul_zero] at eq
      omega
  · intro x
    have eq := congrFun cert.dual (.inl x)
    rw [price_column] at eq
    simpa [model] using eq
  · have c : (model G A w).c ⬝ᵥ Z.x = -(w ⬝ᵥ fares Z) := by
      simp [model, dotProduct, Fintype.sum_sum_type, fares]
    have b : (model G A w).b ⬝ᵥ Z.y = (-2) * ∑ z, amount Z z := by
      simp [model, dotProduct, Fintype.sum_sum_type, amount, mul_sum]
    have eq := cert.tight
    rw [c, b, mul_neg, neg_mul, mul_neg, neg_inj] at eq
    rw [eq, ← mul_assoc, mul_comm (Z.p : ℤ)]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Counting missed traffic and finding a root with low loss -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset WalkLP
open scoped Classical

def misses {V : Type} [Fintype V] (f : Node V → Node V → ℤ) (S : Finset V) : ℤ :=
  ∑ u, ∑ v, if u.1 ∉ S ∧ v.1 ∉ S then f u v else 0

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Expressing the weight deficit by the flow on uncovered arcs -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset WalkLP
open scoped Classical

variable {V : Type}

/-- The total signed capacity is the sum of the endpoint signs over all traffic. -/
private theorem weighted_capacity [Fintype V] (c : V → ℤ) (f : V → Node V → Node V → ℤ) :
    ∑ x, c x * Capacity f x =
      ∑ z, ∑ u, ∑ v, (c u.1 + c v.1) * f z u v := by
  simp only [Capacity, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [incident_sum (fun u : Node V ↦ c u.1) (f z), Fintype.sum_prod_type]
  simp only [mul_sum]

private noncomputable def signAt (A S : Finset V) (x : V) : ℤ :=
  (if x ∈ A then 1 else 0) - 2 * (if x ∈ S then 1 else 0)

private theorem signed_sum [Fintype V] (A S : Finset V) (w : V → ℤ) (q : ℤ) :
    ∑ x, signAt A S x * (q * w x) = q * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) := by
  simp only [signAt, sub_mul, mul_assoc, ite_mul, one_mul, zero_mul,
    sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]
  ring

private theorem arc_loss (G : Graph V) (A S : Finset V) (ind : Independent G S)
    (Z : Solution V) (z : V) (u v : Node V) :
    (signAt A S u.1 + signAt A S v.1) * traffic G A Z z u v =
      2 * (if u.1 ∉ S ∧ v.1 ∉ S then traffic G A Z z u v else 0) := by
  by_cases edge : arc G A u v
  · obtain ⟨hu, hv, adj, _⟩ := edge
    by_cases su : u.1 ∈ S
    · have sv : v.1 ∉ S := fun h ↦ ind su h adj
      norm_num [signAt, hu, hv, su, sv]
    by_cases sv : v.1 ∈ S <;> norm_num [signAt, hu, hv, su, sv]
  simp [traffic, edge]

/-- The independent set may also contain vertices outside the active region. -/
theorem missedArcs :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
      (model G A w).Cert Z → ∀ S : Finset V, Independent G S →
        (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) =
          2 * ∑ z, misses (traffic G A Z z) S := by
  intro V _ G A w Z cert S ind
  have cap := (routed G A w Z cert).2.1
  rw [← signed_sum]
  simp_rw [← cap]
  rw [weighted_capacity]
  simp only [misses, mul_sum]
  exact sum_congr rfl fun z _ ↦ sum_congr rfl fun u _ ↦
    sum_congr rfl fun v _ ↦ arc_loss G A S ind Z z u v

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # A positive root whose missed traffic is small relative to its amount -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset WalkLP
open scoped Classical

/-- Zero-amount roots may still carry traffic. Its nonnegativity suffices
to discard those roots in the averaging argument. -/
private theorem positive_root {V : Type} [Fintype V] (a m : V → ℤ) (K : ℕ)
    (ha : ∀ z, 0 ≤ a z) (hm : ∀ z, 0 ≤ m z) (pos : 0 < ∑ z, a z)
    (bound : ∑ z, m z ≤ (K : ℤ) * ∑ z, a z) :
    ∃ z, 0 < a z ∧ m z ≤ (K : ℤ) * a z := by
  have exists_pos : ∃ z, 0 < a z := by
    by_contra! h
    exact pos.not_ge (sum_nonpos fun z _ ↦ h z)
  obtain ⟨z, hz⟩ := exists_pos
  by_contra! costly
  apply bound.not_gt
  rw [mul_sum]
  refine sum_lt_sum ?_ ⟨z, mem_univ _, costly z hz⟩
  intro y _
  rcases (ha y).eq_or_lt with h | h
  · simpa [← h] using hm y
  exact (costly y h).le

theorem cheapRootOfEq :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
      (model G A w).Cert Z → ∀ S : Finset V,
        (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) =
          2 * ∑ z, misses (traffic G A Z z) S →
      ∀ K : ℕ, 0 < ∑ z, amount Z z →
        (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) ≤
          2 * (K : ℤ) * ∑ z, amount Z z →
        ∃ z, 0 < amount Z z ∧ misses (traffic G A Z z) S ≤ (K : ℤ) * amount Z z := by
  intro V _ G A w Z cert S eq K pos bound
  have flow := (routed G A w Z cert).1
  rw [eq, mul_assoc] at bound
  refine positive_root (amount Z) (fun z ↦ misses (traffic G A Z z) S) K
    (fun z ↦ (flow z).1) ?_ pos (by omega)
  intro z
  refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
  split
  · exact (flow z).2.1 u v
  exact le_rfl

theorem cheapRoot :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
      (model G A w).Cert Z → ∀ S : Finset V, Independent G S →
      ∀ K : ℕ, 0 < ∑ z, amount Z z →
        (Z.q : ℤ) * ((∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x) ≤
          2 * (K : ℤ) * ∑ z, amount Z z →
        ∃ z, 0 < amount Z z ∧ misses (traffic G A Z z) S ≤ (K : ℤ) * amount Z z := by
  intro V _ G A w Z cert S ind
  exact cheapRootOfEq G A w Z cert S (missedArcs G A w Z cert S ind)

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # A positive flow reaches the opposite parity copy -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

/-- If the sink lay outside the reachable set, its cut would have
positive net outflow even though every outgoing arc has zero flow. -/
theorem flowReach :
    ∀ {V : Type} [Fintype V] {f : Node V → Node V → ℤ} {z : V} {k : ℤ},
      Flow f z k → 0 < k →
      CanReach (univ.filter fun e ↦ 0 < f e.1 e.2) (z,false) (z,true) := by
  intro V _ f z k flow pos
  let D := (univ : Finset (Node V × Node V)).filter fun e ↦ 0 < f e.1 e.2
  let c (u : Node V) : ℤ := if CanReach D (z,false) u then 1 else 0
  by_contra miss
  have src : c (z,false) = 1 := ite_eq_left (show CanReach D (z,false) (z,false) from .refl)
  have dst : c (z,true) = 0 := ite_eq_right miss
  have cut : ∑ u, ∑ v, (c u - c v) * f u v ≤ 0 := by
    refine sum_nonpos fun u _ ↦ sum_nonpos fun v _ ↦ ?_
    rcases (flow.2.1 u v).eq_or_lt with zero | live
    · rw [← zero, mul_zero]
    apply mul_nonpos_of_nonpos_of_nonneg _ live.le
    have step : CanReach D (z,false) u → CanReach D (z,false) v :=
      fun path ↦ .tail path (mem_filter.mpr ⟨mem_univ _, live⟩)
    by_cases reach : CanReach D (z,false) u
    · simp [c, reach, step reach]
    unfold c
    rw [ite_eq_right reach]
    split <;> omega
  rw [WalkLP.net_sum] at cut
  simp only [flow.2.2, mul_sub, mul_ite, mul_zero, sum_sub_distrib] at cut
  simp [src, dst] at cut
  exact pos.not_ge cut

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Encoding an independent set along a parity-changing walk -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type}

def dropSet (D : Finset (Node V × Node V)) (S : Finset V) :=
  D.filter fun e ↦ e.1.1 ∉ S ∧ e.2.1 ∉ S

variable [Fintype V]

def touched (D : Finset (Node V × Node V)) : Finset V :=
  univ.filter fun x ↦ ∃ u v, (u,v) ∈ D ∧ (u.1 = x ∨ v.1 = x)

/-- The bit here records membership, independently of the original
parity bits of the endpoints. A missed arc resets the bit to false. -/
def transitions (D H : Finset (Node V × Node V)) : Finset (Node V × Node V) :=
  univ.filter fun e ↦ ∃ u v, (u,v) ∈ D ∧ u.1 = e.1.1 ∧ v.1 = e.2.1 ∧
    e.2.2 = if (u,v) ∈ H then false else !e.1.2

def pattern (D : Finset (Node V × Node V)) (z : V) (H : Finset (Node V × Node V))
    (b : Bool) : Finset V :=
  (touched D).filter fun x ↦ CanReach (transitions D H) (z,b) (x,true)

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # The projected walk has odd length on the touched set -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {z : V}
    {D : Finset (Node V × Node V)} {u v : Node V}

theorem mem_touched {x : V} :
    x ∈ touched D ↔ ∃ a b, (a,b) ∈ D ∧ (a.1 = x ∨ b.1 = x) := by
  simp only [touched, mem_filter, mem_univ, true_and]

private theorem touched_end (path : CanReach D u v) : u = v ∨ v.1 ∈ touched D := by
  cases path with
  | refl => exact .inl rfl
  | tail _ edge => exact .inr (mem_touched.mpr ⟨_, _, edge, .inr rfl⟩)

private theorem projected (ok : ∀ a b, (a,b) ∈ D → arc G A a b)
    (hz : z ∈ touched D) (path : CanReach D (z,false) v) :
    ∃ n, Walk G (touched D) 0 z v.1 v.2 n := by
  induction path with
  | refl => exact ⟨_, .nil hz⟩
  | @tail a b _ edge ih =>
    obtain ⟨_, walk⟩ := ih
    obtain ⟨_, _, adj, dif⟩ := ok a b edge
    have mem : b.1 ∈ touched D := mem_touched.mpr ⟨_, _, edge, .inr rfl⟩
    have par : (a.2 ^^ true) = b.2 := by
      cases ha : a.2 <;> cases hb : b.2 <;> first | rfl | simp [ha,hb] at dif
    exact ⟨_, par ▸ walk.append (.edge 0 walk.finish mem adj)⟩

theorem touchedOdd :
    ∀ {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {z : V}
      {D : Finset (Node V × Node V)}, Thin D (z,false) (z,true) →
      (∀ u v, (u,v) ∈ D → arc G A u v) → touched D ⊆ A ∧ Odd G (touched D) := by
  intro V _ G A z D thin ok
  constructor
  · intro x hx
    obtain ⟨u, v, e, hu | hv⟩ := mem_touched.mp hx
    · exact hu ▸ (ok u v e).1
    · exact hv ▸ (ok u v e).2.1
  have mem : z ∈ touched D := (touched_end thin.1).resolve_left (by simp)
  exact ⟨z, projected ok mem thin.1⟩

theorem dropCount :
    ∀ {V : Type} [Fintype V] (D : Finset (Node V × Node V)) (S : Finset V),
      (dropSet D S).card = (misses (pulse D) S).toNat ∧
        ((dropSet D S).card : ℤ) = misses (pulse D) S := by
  intro V _ D S
  suffices eq : ((dropSet D S).card : ℤ) = misses (pulse D) S by
    exact ⟨by rw [← eq, Int.toNat_natCast], eq⟩
  have count : ((dropSet D S).card : ℤ) =
      ∑ e : Node V × Node V, if e ∈ dropSet D S then (1 : ℤ) else 0 := by
    rw [← sum_filter]
    simp
  rw [count, Fintype.sum_prod_type, misses]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  by_cases hit : u.1 ∉ S ∧ v.1 ∉ S <;> simp [dropSet, pulse, hit]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Recovering the independent set from its missed arcs and initial bit -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A S : Finset V} {z : V}
    {D H : Finset (Node V × Node V)} {u v : Node V}

theorem mem_transitions :
    (u,v) ∈ transitions D H ↔ ∃ a b, (a,b) ∈ D ∧ a.1 = u.1 ∧ b.1 = v.1 ∧
      v.2 = if (a,b) ∈ H then false else !u.2 := by
  simp only [transitions, mem_filter, mem_univ, true_and]

private theorem touched_reach (thin : Thin D (z,false) (z,true)) {x : V} (hx : x ∈ touched D) :
    ∃ v, CanReach D (z,false) v ∧ v.1 = x := by
  obtain ⟨u, v, e, h⟩ := mem_touched.mp hx
  have path := (thinEnds thin u v e).1
  rcases h with rfl | rfl
  · exact ⟨u, path, rfl⟩
  · exact ⟨v, .tail path e, rfl⟩

variable (ok : ∀ a b, (a,b) ∈ D → arc G A a b) (ind : Independent G S)

omit [Fintype V] in
include ok ind in
private theorem follow (e : (u,v) ∈ D) :
    decide (v.1 ∈ S) = if (u,v) ∈ dropSet D S then false else !decide (u.1 ∈ S) := by
  by_cases hu : u.1 ∈ S
  · have hv : v.1 ∉ S := fun h ↦ ind hu h (ok u v e).2.2.1
    simp [dropSet, hu, hv]
  by_cases hv : v.1 ∈ S <;> simp [dropSet, e, hu, hv]

include ok ind in
private theorem read_path (path : CanReach D (z,false) v) :
    CanReach (transitions D (dropSet D S)) (z,decide (z ∈ S)) (v.1,decide (v.1 ∈ S)) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail ih (mem_transitions.mpr ⟨_, _, e, rfl, rfl, follow ok ind e⟩)

include ok ind in
private theorem read_sound
    (path : CanReach (transitions D (dropSet D S)) (z,decide (z ∈ S)) v) :
    v.2 = decide (v.1 ∈ S) := by
  induction path with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨a,b,edge,x,y,step⟩ := mem_transitions.mp e
    rw [step, ih, ← x, ← y, follow ok ind edge]

theorem walkPattern :
    ∀ {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {z : V}
      {D : Finset (Node V × Node V)}, Thin D (z,false) (z,true) →
      (∀ u v, (u,v) ∈ D → arc G A u v) → ∀ S, Independent G S →
        pattern D z (dropSet D S) (decide (z ∈ S)) = S ∩ touched D := by
  intro V _ G A z D thin ok S ind
  ext x
  rw [pattern, mem_filter, mem_inter]
  constructor
  · rintro ⟨hx, path⟩
    exact ⟨of_decide_eq_true (read_sound ok ind path).symm, hx⟩
  · rintro ⟨hs, hx⟩
    obtain ⟨v, path, rfl⟩ := touched_reach thin hx
    exact ⟨hx, by simpa [hs] using read_path ok ind path⟩

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Deterministic extraction of low-loss paths from integral traffic -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Peel

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

def live (f : Node V → Node V → ℤ) : Finset (Node V × Node V) :=
  univ.filter fun e ↦ 0 < f e.1 e.2

def path (L : Numbering V) (z : V) (f : Node V → Node V → ℤ) :=
  route L.node (live f) (z,false) (z,true)

def amount (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V)) : ℤ :=
  (insert k (D.image fun e ↦ f e.1 e.2)).min' (insert_nonempty _ _)

def next (L : Numbering V) (z : V) (k : ℤ) (f : Node V → Node V → ℤ) :
    ℤ × (Node V → Node V → ℤ) :=
  let D := path L z f
  let δ := amount k f D
  (k - δ, fun u v ↦ f u v - δ * pulse D u v)

def state (L : Numbering V) (z : V) (k : ℤ) (f : Node V → Node V → ℤ) :
    ℕ → ℤ × (Node V → Node V → ℤ)
  | 0 => (k,f)
  | j+1 =>
    let p := state L z k f j
    next L z p.1 p.2

end GroupOptimization.DeltaModularIP.Shared.Stable.Peel

end

/-! # Bottleneck of a path carrying positive flow -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Peel

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {k : ℤ} {f g : Node V → Node V → ℤ}
  {D : Finset (Node V × Node V)}

@[simp] theorem mem_live {e : Node V × Node V} : e ∈ live f ↔ 0 < f e.1 e.2 := by
  simp [live]

theorem live_mono (h : g ≤ f) : live g ⊆ live f :=
  fun _ e ↦ mem_live.mpr ((mem_live.mp e).trans_le (h _ _))

section
omit [Fintype V]

theorem amount_le (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V)) :
    amount k f D ≤ k :=
  min'_le _ _ (mem_insert_self _ _)

theorem amount_le_arc (k : ℤ) (f : Node V → Node V → ℤ) {u v} (e : (u,v) ∈ D) :
    amount k f D ≤ f u v :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem (fun p : Node V × Node V ↦ f p.1 p.2) e))

theorem amount_eq (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V)) :
    amount k f D = k ∨ ∃ e ∈ D, f e.1 e.2 = amount k f D := by
  have h : amount k f D ∈ insert k (D.image fun e ↦ f e.1 e.2) := min'_mem _ _
  exact (mem_insert.mp h).imp_right mem_image.mp

end

theorem amount_pos (hk : 0 < k) (sub : D ⊆ live f) : 0 < amount k f D := by
  rcases amount_eq k f D with eq | ⟨e,he,eq⟩
  · exact hk.trans_eq eq.symm
  exact (mem_live.mp (sub he)).trans_eq eq

theorem next_zero (L : Numbering V) (z : V) (nn : ∀ u v, 0 ≤ f u v) :
    next L z 0 f = (0,f) := by
  have zero : amount 0 f (path L z f) = 0 := by
    rcases amount_eq 0 f (path L z f) with eq | ⟨e,_,eq⟩
    · exact eq
    exact le_antisymm (amount_le ..) ((nn _ _).trans_eq eq)
  simp [next, zero]

end GroupOptimization.DeltaModularIP.Shared.Stable.Peel

/-! # Residual conservation and progress

A thin path has unit divergence at its ends. Subtracting its
bottleneck reduces demand by that amount and either finishes the
extraction or removes at least one arc from the positive support.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Peel

open Finset
open scoped Classical

variable {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
  {f : Node V → Node V → ℤ}

theorem path_spec (route_ok : (
    open Matrix in
    ∀ {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W), CanReach D s t →
      route L D s t ⊆ D ∧ Thin (route L D s t) s t)) (h : Flow f z k) (pos : 0 < k) :
    path L z f ⊆ live f ∧ Thin (path L z f) (z,false) (z,true) :=
  route_ok L.node _ _ _ (flowReach h pos)

private theorem subtract {D : Finset (Node V × Node V)} (h : Flow f z k)
    (thin : Thin D (z,false) (z,true)) :
    Flow (fun u v ↦ f u v - amount k f D * pulse D u v) z (k - amount k f D) := by
  refine ⟨sub_nonneg.mpr (amount_le ..), ?_, ?_⟩
  · intro u v
    apply sub_nonneg.mpr
    by_cases e : (u,v) ∈ D
    · simpa [pulse,e] using amount_le_arc k f e
    simpa [pulse,e] using h.2.1 u v
  intro u
  let δ := amount k f D
  calc
    _ = (∑ v, (f u v - f v u)) - δ * ∑ v, (pulse D u v - pulse D v u) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [mul_sub,sub_sub_sub_comm]
    _ = _ := by
      rw [h.2.2, thinPulse thin]
      by_cases s : u = (z,false) <;> by_cases t : u = (z,true) <;>
        simp [s,t,δ]
      omega

theorem next_spec (route_ok : (
    open Matrix in
    ∀ {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W), CanReach D s t →
      route L D s t ⊆ D ∧ Thin (route L D s t) s t)) (h : Flow f z k) :
    let p := next L z k f
    Flow p.2 z p.1 ∧ p.1 ≤ k ∧ p.2 ≤ f := by
  rcases h.1.eq_or_lt with eq | pos
  · subst k
    rw [next_zero L z h.2.1]
    exact ⟨h,le_rfl,le_rfl⟩
  obtain ⟨sub,thin⟩ := path_spec L route_ok h pos
  have a := (amount_pos pos sub).le
  refine ⟨subtract h thin,sub_le_self _ a,fun u v ↦ sub_le_self _ (mul_nonneg a ?_)⟩
  unfold pulse
  split
  · exact zero_le_one
  exact le_rfl

theorem next_progress (route_ok : (
    open Matrix in
    ∀ {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W), CanReach D s t →
      route L D s t ⊆ D ∧ Thin (route L D s t) s t)) (h : Flow f z k) (pos : 0 < k)
    (more : 0 < (next L z k f).1) :
    (live (next L z k f).2).card < (live f).card := by
  obtain ⟨sub,_⟩ := path_spec L route_ok h pos
  refine card_lt_card ⟨live_mono (next_spec L route_ok h).2.2, ?_⟩
  intro rev
  rcases amount_eq k f (path L z f) with eq | ⟨⟨u,v⟩,e,eq⟩
  · simp [next,eq] at more
  have he := mem_live.mp (rev (sub e))
  change 0 < f u v - amount k f (path L z f) * pulse (path L z f) u v at he
  change f u v = _ at eq
  rw [pulse, ite_eq_left e, mul_one, eq, sub_self] at he
  exact lt_irrefl _ he

theorem residual : (
    open Matrix in
    ∀ {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W), CanReach D s t →
      route L D s t ⊆ D ∧ Thin (route L D s t) s t) → (
    ∀ {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
      {f : Node V → Node V → ℤ}, Flow f z k → ∀ j : ℕ,
      let p := state L z k f j
      Flow p.2 z p.1 ∧ p.1 ≤ k ∧ p.2 ≤ f ∧
        (0 < p.1 → Thin (path L z p.2) (z,false) (z,true) ∧ path L z p.2 ⊆ live f)) := by
  intro route_ok V _ L z k f h j
  have all (t : ℕ) :
      let p := state L z k f t
      Flow p.2 z p.1 ∧ p.1 ≤ k ∧ p.2 ≤ f := by
    induction t with
    | zero => exact ⟨h,le_rfl,le_rfl⟩
    | succ t ih =>
      obtain ⟨step,small,le⟩ := next_spec L route_ok ih.1
      exact ⟨step,small.trans ih.2.1,le.trans ih.2.2⟩
  obtain ⟨flow,small,le⟩ := all j
  refine ⟨flow,small,le,fun pos ↦ ?_⟩
  obtain ⟨sub,thin⟩ := path_spec L route_ok flow pos
  exact ⟨thin,sub.trans (live_mono le)⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Peel

/-! # A path with few missed arcs

If the current path is too costly, removing any positive amount
along it leaves strict slack in the loss bound. This forces positive
residual demand and hence a strict decrease in support size.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Peel

open Finset
open scoped Classical

variable {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
  {f : Node V → Node V → ℤ} {K : ℕ} {S : Finset V}

theorem state_shift (z : V) (k : ℤ) (f : Node V → Node V → ℤ) (j : ℕ) :
    state L z k f (j+1) = state L z (next L z k f).1 (next L z k f).2 j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [state, ih]
    rfl

theorem misses_next (z : V) (k : ℤ) (f : Node V → Node V → ℤ) (S : Finset V) :
    misses (next L z k f).2 S =
      misses f S - amount k f (path L z f) * misses (pulse (path L z f)) S := by
  simp only [misses, next, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  split <;> simp

private theorem keep_going (route_ok : (
    open Matrix in
    ∀ {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W), CanReach D s t →
      route L D s t ⊆ D ∧ Thin (route L D s t) s t)) (h : Flow f z k) (pos : 0 < k)
    (bound : misses f S ≤ (K : ℤ) * k)
    (bad : (K : ℤ) < misses (pulse (path L z f)) S) :
    let p := next L z k f
    0 < p.1 ∧ misses p.2 S ≤ (K : ℤ) * p.1 := by
  let p := next L z k f
  have nn : 0 ≤ misses p.2 S := by
    refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
    split
    · exact (next_spec L route_ok h).1.2.1 u v
    exact le_rfl
  have strict : misses p.2 S < (K : ℤ) * p.1 := by
    rw [misses_next]
    change _ < (K : ℤ) * (k - amount k f (path L z f))
    rw [mul_sub, mul_comm (K : ℤ) (amount ..)]
    have loss := mul_lt_mul_of_pos_left bad (amount_pos pos (path_spec L route_ok h pos).1)
    omega
  exact ⟨pos_of_mul_pos_right (nn.trans_lt strict) (Int.natCast_nonneg K),strict.le⟩

private theorem find_path (route_ok : (
    open Matrix in
    ∀ {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W), CanReach D s t →
      route L D s t ⊆ D ∧ Thin (route L D s t) s t)) (n : ℕ) (count : (live f).card ≤ n)
    (h : Flow f z k) (pos : 0 < k) (bound : misses f S ≤ (K : ℤ) * k) :
    ∃ j : Fin n, 0 < (state L z k f j.val).1 ∧
      misses (pulse (path L z (state L z k f j.val).2)) S ≤ (K : ℤ) := by
  induction n generalizing k f with
  | zero =>
    have reach : CanReach (live f) (z,false) (z,true) := flowReach h pos
    cases reach with
    | tail _ e => exact ((card_pos.mpr ⟨_,e⟩).not_ge count).elim
  | succ n ih =>
    by_cases good : misses (pulse (path L z f)) S ≤ (K : ℤ)
    · exact ⟨0,pos,good⟩
    obtain ⟨more,cheap⟩ := keep_going L route_ok h pos bound (lt_of_not_ge good)
    have fewer := (next_progress L route_ok h pos more).trans_le count
    obtain ⟨j,hj⟩ := ih (Nat.le_of_lt_succ fewer) (next_spec L route_ok h).1 more cheap
    refine ⟨j.succ,?_⟩
    rw [Fin.val_succ,state_shift]
    exact hj

theorem cheapPath : (
    open Matrix in
    ∀ {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W), CanReach D s t →
      route L D s t ⊆ D ∧ Thin (route L D s t) s t) → (
    ∀ {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
      {f : Node V → Node V → ℤ}, Flow f z k → ∀ (K : ℕ) (S : Finset V),
      0 < k → misses f S ≤ (K : ℤ) * k →
        ∃ j : Fin (L.node.n * L.node.n),
          0 < (state L z k f j.val).1 ∧
            misses (pulse (path L z (state L z k f j.val).2)) S ≤ (K : ℤ)) := by
  intro route_ok V _ L z k f h K S pos bound
  have card : Fintype.card (Node V) = L.node.n :=
    (Fintype.card_congr L.node.e.symm).trans (Fintype.card_fin _)
  refine find_path L route_ok _ ?_ h pos bound
  simpa only [Fintype.card_prod, card] using card_le_univ (live f)

end GroupOptimization.DeltaModularIP.Shared.Stable.Peel

/-! # Evaluating the root and step rows

The formulas work both for rational feasibility and for integer
certificates. When an arc returns to the same physical site, its
two endpoint terms still contribute separately.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}
    {K : Type} [CommRing K] (k : ℤ →+* K) (X : Col V → K)

private theorem unit_sum {T : Type} [Fintype T] (u : T) (Y : T → K) :
    (∑ t, k (unit u t) * Y t) = Y u := by
  simp [unit, apply_ite]

theorem root_row (z : V) :
    ((model G A w).A.map k *ᵥ X) (.inl z) =
      X (.inr (z,(z,true))) - X (.inr (z,(z,false))) := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [model, map_apply, of_apply, entries, map_zero, zero_mul, sum_const_zero,
    zero_add, map_sub, sub_mul, sum_sub_distrib, unit_sum]

theorem step_row (z : V) (u v : Node V) :
    ((model G A w).A.map k *ᵥ X) (.inr (z,u,v)) =
      if arc G A u v then X (.inr (z,u)) - X (.inr (z,v)) -
        (X (.inl u.1) + X (.inl v.1)) else 0 := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  by_cases edge : arc G A u v
  · simp only [model, map_apply, of_apply, entries, ite_eq_left edge, map_neg, map_add, map_sub,
      neg_mul, add_mul, sub_mul, sum_neg_distrib, sum_add_distrib, sum_sub_distrib, unit_sum]
    rw [add_comm, ← sub_eq_add_neg]
  simp [model, entries, edge]

end GroupOptimization.DeltaModularIP.Shared.Stable.WalkLP

/-! # Validity of the odd-walk program

The two orientations of an edge cancel the parity potentials in
any recession direction. Charging endpoint fares to supporting
edges then bounds the objective.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix WalkLP
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

private theorem recession_edge {R : Col V → ℚ}
    (rec : (model G A w).A.map (Int.castRingHom ℚ) *ᵥ R ≤ 0)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (e : G.adj x y) :
    0 ≤ R (.inl x) + R (.inl y) := by
  have fwd : arc G A (x,false) (y,true) := ⟨hx, hy, e, by simp⟩
  have bwd : arc G A (y,true) (x,false) := ⟨hy, hx, G.sym e, by simp⟩
  have h := rec (.inr (x,(x,false),(y,true)))
  have k := rec (.inr (x,(y,true),(x,false)))
  rw [step_row, ite_eq_left fwd, Pi.zero_apply] at h
  rw [step_row, ite_eq_left bwd, Pi.zero_apply] at k
  linarith

theorem validModel :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ),
      Supported G A w → (model G A w).Ok ∧ (model G A w).Small 2 := by
  rintro V _ G A w ⟨μ, loads, hw⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let X : Col V → ℚ := Sum.elim (fun _ ↦ 1) (fun r ↦ if r.2.2 then -1 else 1)
    refine ⟨X, ?_⟩
    rintro (z | ⟨z, ⟨x,d⟩, ⟨y,b⟩⟩)
    · rw [root_row]
      norm_num [X, model]
    · rw [step_row]
      split <;> cases d <;> cases b <;> norm_num [X, model]
  · intro R rec
    have bound : 0 ≤ ∑ x, mass μ x * R (.inl x) := by
      rw [chargeSum μ (fun x ↦ R (.inl x))]
      refine sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_
      by_cases zero : μ x y = 0
      · simp [zero]
      obtain ⟨hx, hy, e⟩ := loads.supported x y zero
      exact mul_nonneg (loads.nonneg x y) (recession_edge rec hx hy e)
    rw [dotProduct, Fintype.sum_sum_type]
    simpa [model, neg_mul, hw] using bound
  · rintro (z | ⟨z,u,v⟩) (x | p) <;>
      simp only [model, of_apply, entries, WalkLP.unit] <;> (try split_ifs) <;> decide

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Bounded subsets in the order of a fixed enumeration

Decode the index as a tuple of K slots. Each slot either names one
element or uses the final index to contribute no element.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {W : Type} (L : Numbering W)

def slot (i : Fin (L.n+1)) : Finset W :=
  if h : i.val < L.n then {L.e ⟨i.val,h⟩} else ∅

def smallSet : (K : ℕ) → Fin ((L.n+1)^K) → Finset W
  | 0, _ => ∅
  | K+1, a =>
    let p : Fin ((L.n+1)^K) × Fin (L.n+1) := finProdFinEquiv.symm a
    smallSet K p.1 ∪ slot L p.2

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Size and coverage of the tuple enumeration -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Graphic.Grid
open scoped Classical

variable {W : Type} (L : Numbering W)

theorem mem_slot (a : Fin (L.n+1)) (i : Fin L.n) :
    L.e i ∈ slot L a ↔ i.val = a.val := by
  unfold slot
  split
  · rw [mem_singleton, L.e.injective.eq_iff, Fin.ext_iff]
  simp only [notMem_empty, false_iff]
  omega

theorem smallSet_succ (K : ℕ) (a : Fin ((L.n+1)^(K+1))) :
    smallSet L (K+1) a = smallSet L K (row a) ∪ slot L (col a) := rfl

theorem smallSet_card (K : ℕ) (a : Fin ((L.n+1)^K)) : (smallSet L K a).card ≤ K := by
  induction K with
  | zero => exact le_rfl
  | succ K ih =>
    rw [smallSet_succ]
    refine (card_union_le _ _).trans (Nat.add_le_add (ih _) ?_)
    unfold slot
    split <;> simp

theorem smallSet_covers (K : ℕ) (S : Finset W) (h : S.card ≤ K) :
    ∃ a, smallSet L K a = S := by
  induction K generalizing S with
  | zero =>
    exact ⟨⟨0,by simp⟩,(card_eq_zero.mp (Nat.eq_zero_of_le_zero h)).symm⟩
  | succ K ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · obtain ⟨a,ha⟩ := ih ∅ (by simp)
      refine ⟨_, (smallSet_succ L K (pack a (Fin.last L.n))).trans ?_⟩
      rw [row_pack,col_pack,ha]
      simp [slot]
    obtain ⟨a,ha⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    let i := L.e.symm x
    have one : slot L i.castSucc = {x} := by
      rw [slot,dite_eq_left (show i.castSucc.val < L.n from i.isLt)]
      exact congrArg singleton (L.e.apply_symm_apply x)
    refine ⟨_, (smallSet_succ L K (pack a i.castSucc)).trans ?_⟩
    rw [row_pack,col_pack,ha,one,union_comm,singleton_union,insert_erase hx]

theorem smallSets :
    ∀ {W : Type} (L : Numbering W) (K : ℕ),
      (∀ a, (smallSet L K a).card ≤ K) ∧
      ∀ S : Finset W, S.card ≤ K → ∃ a, smallSet L K a = S := fun L K ↦ ⟨smallSet_card L K,smallSet_covers L K⟩

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # Machine programs for subsets of vertices and ordered pairs

For one tuple index, recursively extract the last slot and compare
it with each vertex number. The absent slot never matches a vertex.
Pair sets use the same routine followed by reshaping into a table.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {W : Ω → Type} {L : ∀ i, Numbering (W i)}

theorem smallCount (K : ℕ) {n : Ω → ℕ} (size : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx ((n i+1)^K)) := by
  induction K with
  | zero => exact Run.one E
  | succ K ih => exact ih.mul (size.add (Run.one E))

theorem smallCode (K : ℕ) {a : ∀ i, Fin (((L i).n+1)^K)}
    (size : SP E (fun i ↦ .idx (L i).n)) (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ (L i).bits (smallSet (L i) K (a i))) := by
  unfold Numbering.bits Numbering.table
  induction K with
  | zero =>
    refine size.vec fun D _ _ ↦ (Run.no D).congr fun i ↦ ?_
    simp [smallSet]
  | succ K ih =>
    have count := smallCount K size
    have width := size.add (Run.one E)
    have tail := ih (a := fun i ↦ Graphic.Grid.row (a i)) (count.gridRow width idx)
    have head := width.unpackVertex count idx
    refine size.vec fun _ l key ↦ ?_
    have old := (tail.pull l).get (i := fun i ↦ i.2) key
    refine (old.disj (key.eq (head.pull l))).iff fun i ↦ ?_
    rw [smallSet_succ,mem_union,mem_slot]
    rfl

private theorem prod_pack {T : Type} (M : Numbering T) (u v : Fin M.n) :
    (M.prod M).e (Graphic.Grid.pack u v) = (M.e u,M.e v) :=
  congrArg (Equiv.prodCongr M.e M.e) (finProdFinEquiv.symm_apply_apply (u,v))

theorem smallEdges (K : ℕ) {a : ∀ i, Fin ((((L i).prod (L i)).n+1)^K)}
    (size : SP E (fun i ↦ .idx (L i).n)) (idx : SP E (fun i ↦ .idx (a i).val)) :
    SP E (fun i ↦ (L i).edges (smallSet ((L i).prod (L i)) K (a i))) := by
  have bits := smallCode K (L := fun i ↦ (L i).prod (L i)) (a := a) (size.mul size) idx
  unfold Numbering.bits Numbering.table at bits
  unfold Numbering.edges Numbering.table
  refine size.vec fun _ l u ↦ (size.pull l).vec fun _ r v ↦ ?_
  have key := (size.pull (r.trans l)).packIndex (u.pull r) v
  refine ((bits.pull (r.trans l)).get
    (i := fun i ↦ Graphic.Grid.pack i.1.2 i.2) key).congr fun i ↦ ?_
  apply congrArg Value.bit
  apply decide_eq_decide.mpr
  rw [prod_pack]

end GroupOptimization.DeltaModularIP.Shared.Stable

/-! # A fixed sequence of trials for all targets and profit comparisons -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset Matrix
open scoped Classical

open WalkLP

namespace Scan

variable {V : Type} (L : Numbering V)

def arcs := L.node.prod L.node

def iterations := Numbering.fin (arcs L).n

def guesses (K : ℕ) := Numbering.fin (((arcs L).n + 1)^K)

def trials (K : ℕ) :=
  L.prod ((iterations L).prod ((guesses L K).prod Numbering.binary))

variable [Fintype V] (G : Graph V) (A : Finset V) (Z : Solution V)

def current (z : V) (j : ℕ) := Peel.state L z (amount Z z) (traffic G A Z z) j

/-- At a positive iteration the path is independent of all the
choices used to propagate a candidate pattern along it. -/
def trial (K : ℕ) (z : V) (j : Fin (iterations L).n) (q : Fin (guesses L K).n)
    (b : Bool) : Cut V :=
  let p := current L G A Z z j.val
  let D := Peel.path L z p.2
  ⟨0 < p.1, touched D, pattern D z (smallSet (arcs L) K q) b⟩

def array (K : ℕ) (i : Fin (trials L K).n) : Cut V :=
  let d := (trials L K).e i
  trial L G A Z K d.1 d.2.1 d.2.2.1 d.2.2.2

end Scan

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Extracting a low-loss route without an external path algorithm -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Peel

open Finset
open scoped Classical

theorem allResiduals :
    ∀ {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
      {f : Node V → Node V → ℤ}, Flow f z k → ∀ j : ℕ,
      let p := state L z k f j
      Flow p.2 z p.1 ∧ p.1 ≤ k ∧ p.2 ≤ f ∧
        (0 < p.1 → Thin (path L z p.2) (z,false) (z,true) ∧ path L z p.2 ⊆ live f) := residual thinRoute

/-- The path list depends only on the ordered flow data. The set used
to measure loss may be chosen after all the paths are fixed. -/
theorem extractPath :
    ∀ {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
      {f : Node V → Node V → ℤ}, Flow f z k → ∀ (K : ℕ) (S : Finset V),
      0 < k → misses f S ≤ (K : ℤ) * k →
        ∃ j : Fin (L.node.n * L.node.n),
          0 < (state L z k f j.val).1 ∧
            misses (pulse (path L z (state L z k f j.val).2)) S ≤ (K : ℤ) := cheapPath thinRoute

end GroupOptimization.DeltaModularIP.Shared.Stable.Peel

end

/-! # Every closed odd walk crosses the required price gap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

open Matrix WalkLP

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ} {Z : Solution V}

private theorem balance (h : (model G A w).Cert Z) (z : V) (u v : Node V) (e : arc G A u v) :
    Z.x (.inr (z,u)) - Z.x (.inr (z,v)) ≤ fares Z u.1 + fares Z v.1 := by
  have p := h.primal (.inr (z,u,v))
  change (((model G A w).A.map (RingHom.id ℤ)) *ᵥ Z.x) (.inr (z,u,v)) ≤ (Z.p : ℤ)*0 at p
  rw [step_row,ite_eq_left e,mul_zero,sub_nonpos] at p
  exact p

theorem physicalPrice (h : (model G A w).Cert Z) : Nonneg G A (fares Z) := by
  intro x hx y hy e
  have p : Z.x (.inr (x,(x,false))) - Z.x (.inr (x,(y,true))) ≤ fares Z x + fares Z y :=
    balance h x (x,false) (y,true) ⟨hx,hy,e,by simp⟩
  have q : Z.x (.inr (x,(y,true))) - Z.x (.inr (x,(x,false))) ≤ fares Z y + fares Z x :=
    balance h x (y,true) (x,false) ⟨hy,hx,G.sym e,by simp⟩
  linarith

theorem walkPrice (h : (model G A w).Cert Z) (z : V) {x y : V}
    {b : Bool} {n : ℕ} (path : Walk G A (fares Z) x y b n) (d : Bool) :
    Z.x (.inr (z,(x,d))) - Z.x (.inr (z,(y,b ^^ d))) ≤ n := by
  induction path generalizing d with
  | nil => cases d <;> simp
  | @step x v y b n hx e tail ih =>
    have step : Z.x (.inr (z,(x,d))) - Z.x (.inr (z,(v,!d))) ≤ fares Z x + fares Z v :=
      balance h z (x,d) (v,!d) ⟨hx,tail.start,e,by simp⟩
    have parity : (!b ^^ d) = (b ^^ !d) := by cases b <;> cases d <;> decide
    rw [parity,Nat.cast_add]
    have bound : fares Z x + fares Z v ≤ (length (fares Z) x v : ℤ) := by unfold length; omega
    linarith [ih (!d)]

theorem priceWitness :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
      (model G A w).Cert Z → Nonneg G A (fares Z) ∧ Girth G A (fares Z) (2*Z.p) := by
  intro V _ G A w Z h
  refine ⟨physicalPrice h,?_⟩
  intro x n path
  have bound := walkPrice h x path false
  have gap := h.primal (.inl x)
  change (((model G A w).A.map (RingHom.id ℤ)) *ᵥ Z.x) (.inl x) ≤ (Z.p : ℤ)*(-2) at gap
  rw [root_row] at gap
  change Z.x (.inr (x,(x,false))) - Z.x (.inr (x,(x,true))) ≤ n at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # A positive trial always cuts out an odd region -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Scan

open Finset
open scoped Classical

open WalkLP

variable {V : Type} [Fintype V] (L : Numbering V) {G : Graph V} {A : Finset V}
    {w : V → ℤ} {Z : Solution V} {z : V} {S : Finset V} {K r : ℕ}

theorem path_info (cert : (model G A w).Cert Z) {j : ℕ}
    (good : 0 < (current L G A Z z j).1) :
    let D := Peel.path L z (current L G A Z z j).2
    Thin D (z,false) (z,true) ∧ ∀ u v, (u,v) ∈ D → arc G A u v := by
  obtain ⟨thin,sub⟩ := (Peel.allResiduals L ((routed G A w Z cert).1 z) j).2.2.2 good
  refine ⟨thin,fun u v mem ↦ ?_⟩
  have pos : 0 < traffic G A Z z u v := (mem_filter.mp (sub mem)).2
  by_contra h
  simp [traffic,h] at pos

theorem valid (cert : (model G A w).Cert Z)
    (i : Fin (trials L K).n) (ready : (array L G A Z K i).ready) :
    let a := array L G A Z K i
    a.block ⊆ A ∧ Odd G a.block ∧ a.chosen ⊆ a.block := by
  let d := (trials L K).e i
  obtain ⟨thin,active⟩ := path_info L cert (z := d.1) (j := d.2.1.val) ready
  obtain ⟨sub,odd⟩ := touchedOdd thin active
  exact ⟨sub,odd,filter_subset _ _⟩

theorem positive (cert : (model G A w).Cert Z)
    (h : ∃ i, (array L G A Z K i).ready) : 0 < ∑ z, amount Z z := by
  obtain ⟨i,hi⟩ := h
  let d := (trials L K).e i
  have flow := (routed G A w Z cert).1
  have step := Peel.allResiduals L (flow d.1) d.2.1.val
  exact sum_pos' (fun z _ ↦ (flow z).1) ⟨d.1,mem_univ _,lt_of_lt_of_le hi step.2.1⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Scan

end

/-! # Fractional stable sets and their edge prices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type}

/-- The upper bound is zero off the active set. Loops count their endpoint twice. -/
structure Feasible (G : Graph V) (A : Finset V) (x : V → ℚ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  upper : ∀ i, x i ≤ 1
  outside : ∀ i, i ∉ A → x i = 0
  edge : ∀ i ∈ A, ∀ j ∈ A, G.adj i j → x i + x j ≤ 1

abbrev Row (V : Type) := V ⊕ V ⊕ (V × V)

def active (G : Graph V) (A : Finset V) (i j : V) : Prop :=
  i ∈ A ∧ j ∈ A ∧ G.adj i j

def unit (i j : V) : ℤ := if i = j then 1 else 0

def entries (G : Graph V) (A : Finset V) : Row V → V → ℤ
  | .inl i, k => -unit i k
  | .inr (.inl i), k => unit i k
  | .inr (.inr (i,j)), k => if active G A i j then unit i k + unit j k else 0

def model (G : Graph V) (A : Finset V) (w : V → ℤ) : FiniteLP.Problem (Row V) V where
  A := Matrix.of (entries G A)
  b := Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ if i ∈ A then 1 else 0) (fun _ ↦ 1))
  c := w

abbrev Solution (V : Type) := FiniteLP.Witness (Row V) V

def point (Z : Solution V) (i : V) : ℚ := Z.x i / (Z.p : ℚ)

def prices (G : Graph V) (A : Finset V) (Z : Solution V) (i j : V) : ℚ :=
  if active G A i j then Z.y (.inr (.inr (i,j))) / (Z.q : ℚ) else 0

variable [Fintype V]

def profit (w : V → ℤ) (x : V → ℚ) := ∑ i, (w i : ℚ) * x i

structure Optimal (G : Graph V) (A : Finset V) (w : V → ℤ) (x : V → ℚ)
    : Prop extends Feasible G A x where
  best : ∀ y, Feasible G A y → profit w y ≤ profit w x

/-- The mass includes both orientations. At a fractional vertex
neither bound contributes to the price. -/
structure Prices (G : Graph V) (A : Finset V) (w : V → ℤ) (x : V → ℚ)
    (μ : V → V → ℚ) : Prop where
  loads : Loads G A μ
  tight : ∀ i j, 0 < μ i j → x i + x j = 1
  fractional : ∀ i, 0 < x i → x i < 1 → mass μ i = w i
  one : ∀ i, x i = 1 → mass μ i ≤ w i
  zero : ∀ i ∈ A, x i = 0 → (w i : ℚ) ≤ mass μ i

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

end

/-! # Reading the three types of inequalities -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

theorem lower_row (x : V → ℚ) (i : V) :
    ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ x) (.inl i) = -x i := by
  simp [model, mulVec, dotProduct, entries, unit, apply_ite]

theorem upper_row (x : V → ℚ) (i : V) :
    ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ x) (.inr (.inl i)) = x i := by
  simp [model, mulVec, dotProduct, entries, unit, apply_ite]

theorem edge_row (x : V → ℚ) (i j : V) :
    ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ x) (.inr (.inr (i,j))) =
      if active G A i j then x i + x j else 0 := by
  by_cases h : active G A i j
  · simp only [model, mulVec, dotProduct, map_apply, of_apply, entries, ite_eq_left h,
      map_add, add_mul, sum_add_distrib]
    simp [unit, apply_ite]
  simp [model, mulVec, dotProduct, entries, h]

theorem feasible_iff (x : V → ℚ) :
    Feasible G A x ↔ (model G A w).A.map (Int.castRingHom ℚ) *ᵥ x ≤
      (fun i ↦ ((model G A w).b i : ℚ)) := by
  constructor
  · intro h
    rintro (i | i | ⟨i,j⟩)
    · rw [lower_row]
      simpa [model] using h.nonneg i
    · rw [upper_row]
      by_cases hi : i ∈ A
      · simpa [model, hi] using h.upper i
      simp [model, hi, h.outside i hi]
    · rw [edge_row]
      split
      · next e => simpa [model] using h.edge i e.1 j e.2.1 e.2.2
      simp [model]
  · intro h
    have nn (i : V) : 0 ≤ x i := by
      have lo := h (.inl i)
      rw [lower_row] at lo
      simpa [model] using lo
    have ub (i : V) : x i ≤ if i ∈ A then 1 else 0 := by
      have hi := h (.inr (.inl i))
      rw [upper_row] at hi
      simpa [model, apply_ite] using hi
    refine ⟨nn, fun i ↦ (ub i).trans ?_, ?_, ?_⟩
    · split <;> simp
    · intro i hi
      exact le_antisymm (by simpa [hi] using ub i) (nn i)
    · intro i hi j hj e
      have bd := h (.inr (.inr (i,j)))
      rw [edge_row, ite_eq_left (show active G A i j from ⟨hi,hj,e⟩)] at bd
      simpa [model] using bd

theorem validModel :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ),
      (model G A w).Ok ∧ (model G A w).Small 2 := by
  intro V _ G A w
  refine ⟨⟨⟨0, (feasible_iff _).mp ?_⟩, ?_⟩, ?_⟩
  · constructor <;> simp
  · intro x h
    have hz : x = 0 := by
      funext i
      have lo := h (.inl i)
      have hi := h (.inr (.inl i))
      rw [lower_row, Pi.zero_apply] at lo
      rw [upper_row, Pi.zero_apply] at hi
      exact le_antisymm hi (neg_nonpos.mp lo)
    rw [hz, dotProduct_zero]
  · rintro (i | i | ⟨i,j⟩) k <;>
      simp only [model, of_apply, entries, unit] <;> split_ifs <;> decide

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

/-! # Normalizing the two scales of a stable-set certificate -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

noncomputable def multiplier (Z : Solution V) (r : Row V) : ℚ := Z.y r / (Z.q : ℚ)

variable {Z : Solution V} (h : (model G A w).Cert Z)

include h

theorem feasible_point : Feasible G A (point Z) := by
  apply (feasible_iff (w := w) _).mpr
  intro i
  have pos : 0 < (Z.p : ℚ) := by exact_mod_cast h.pos
  have bound : (((model G A w).A *ᵥ Z.x) i : ℚ) ≤ (Z.p : ℚ) * ((model G A w).b i : ℚ) := by
    exact_mod_cast (show _ ≤ (Z.p : ℤ) * (model G A w).b i from h.primal i)
  rw [mul_comm] at bound
  simpa [mulVec, dotProduct, point, ← mul_div_assoc, ← sum_div] using
    (div_le_iff₀ pos).mpr bound

theorem multiplier_nonneg (r : Row V) : 0 ≤ multiplier Z r := by
  exact div_nonneg (by exact_mod_cast (show 0 ≤ Z.y r from h.nonneg r)) (by positivity)

theorem dual_eq :
    ((model G A w).A.map (Int.castRingHom ℚ))ᵀ *ᵥ multiplier Z = fun i ↦ (w i : ℚ) := by
  funext i
  have pos : 0 < (Z.q : ℚ) := by exact_mod_cast h.denom
  have eq : (((model G A w).Aᵀ *ᵥ Z.y) i : ℚ) = (Z.q : ℚ) * (w i : ℚ) := by
    exact_mod_cast (show _ = (Z.q : ℤ) * w i from congrFun h.dual i)
  rw [mul_comm] at eq
  simpa [mulVec, dotProduct, multiplier, ← mul_div_assoc, ← sum_div] using
    (div_eq_iff pos.ne').mpr eq

theorem dual_value :
    multiplier Z ⬝ᵥ (fun i ↦ ((model G A w).b i : ℚ)) = profit w (point Z) := by
  have hp : 0 < (Z.p : ℚ) := by exact_mod_cast h.pos
  have hq : 0 < (Z.q : ℚ) := by exact_mod_cast h.denom
  have eq : (Z.q : ℚ) * ((w ⬝ᵥ Z.x : ℤ) : ℚ) =
      (Z.p : ℚ) * (((model G A w).b ⬝ᵥ Z.y : ℤ) : ℚ) := by
    exact_mod_cast h.tight
  rw [mul_comm, mul_comm (Z.p : ℚ)] at eq
  rw [dotProduct_comm]
  simpa [dotProduct, multiplier, profit, point, ← mul_div_assoc, ← sum_div] using
    (div_eq_div_iff hq.ne' hp.ne').mpr eq.symm

theorem dual_evaluation (x : V → ℚ) :
    multiplier Z ⬝ᵥ ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ x) = profit w x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dual_eq h]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

/-! # Optimality and complementary slackness -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

variable {Z : Solution V} (h : (model G A w).Cert Z)

include h

theorem optimal_point : Optimal G A w (point Z) := by
  refine ⟨feasible_point h, fun x hx ↦ ?_⟩
  rw [← dual_evaluation h, ← dual_value h]
  exact sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
    ((feasible_iff (w := w) _).mp hx r) (multiplier_nonneg h r)

theorem saturated (r : Row V) (hr : 0 < multiplier Z r) :
    ((model G A w).A.map (Int.castRingHom ℚ) *ᵥ point Z) r =
      ((model G A w).b r : ℚ) := by
  let lhs := (model G A w).A.map (Int.castRingHom ℚ) *ᵥ point Z
  let rhs := fun i ↦ ((model G A w).b i : ℚ)
  have le : lhs ≤ rhs := (feasible_iff _).mp (feasible_point h)
  have zero : multiplier Z ⬝ᵥ (rhs - lhs) = 0 := by
    rw [dotProduct_sub, dual_value h, dual_evaluation h, sub_self]
  have t := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i ↦ multiplier Z i * ((rhs - lhs) i))
    (fun i _ ↦ mul_nonneg (multiplier_nonneg h i) (sub_nonneg.mpr (le i)))).mp
      zero r (mem_univ r)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left hr.ne')).symm

theorem lower_zero (i : V) (hi : 0 < point Z i) :
    multiplier Z (.inl i) = 0 := by
  refine (multiplier_nonneg h _).eq_or_lt.resolve_right (fun pos ↦ ?_) |>.symm
  have eq := saturated h _ pos
  rw [lower_row] at eq
  exact hi.ne' (by simpa [model] using eq)

theorem upper_zero (i : V) (mem : i ∈ A) (hi : point Z i < 1) :
    multiplier Z (.inr (.inl i)) = 0 := by
  refine (multiplier_nonneg h _).eq_or_lt.resolve_right (fun pos ↦ ?_) |>.symm
  have eq := saturated h _ pos
  rw [upper_row] at eq
  exact hi.ne (by simpa [model, mem] using eq)

theorem prices_loads : Loads G A (prices G A Z) := by
  constructor
  · intro i j
    unfold prices
    split
    · exact multiplier_nonneg h _
    · exact le_rfl
  · intro i j nz
    by_contra bad
    exact nz (ite_eq_right (show ¬ active G A i j from bad))

theorem prices_tight (i j : V) (pos : 0 < prices G A Z i j) :
    point Z i + point Z j = 1 := by
  have act : active G A i j := (prices_loads h).supported i j pos.ne'
  rw [prices, ite_eq_left act] at pos
  have eq := saturated h (.inr (.inr (i,j))) pos
  rw [edge_row, ite_eq_left act] at eq
  simpa [model] using eq

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

/-! # Endpoint prices for a fractional stable set -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}

variable {Z : Solution V}

/-- In a dual evaluation the two orientations are charged to both endpoints.
This includes both contributions when the endpoints coincide. -/
private theorem evaluation (h : (model G A w).Cert Z) (x : V → ℚ) :
    profit w x = (∑ i, multiplier Z (.inl i) * (-x i)) +
      ((∑ i, multiplier Z (.inr (.inl i)) * x i) +
       ∑ i, mass (prices G A Z) i * x i) := by
  rw [← dual_evaluation h, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, chargeSum (prices G A Z) x]
  simp only [lower_row, upper_row, edge_row]
  congr 2
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases act : active G A i j <;> simp [prices, act, multiplier]

theorem balance (h : (model G A w).Cert Z) (i : V) :
    (w i : ℚ) = -multiplier Z (.inl i) +
      (multiplier Z (.inr (.inl i)) + mass (prices G A Z) i) := by
  simpa [profit, mul_ite] using evaluation h (fun j ↦ if j = i then 1 else 0)

theorem certified :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ) (Z : Solution V),
      (model G A w).Cert Z →
        Optimal G A w (point Z) ∧ Prices G A w (point Z) (prices G A Z) := by
  intro V _ G A w Z h
  refine ⟨optimal_point h, prices_loads h, prices_tight h, ?_, ?_, ?_⟩
  · intro i pos lt
    have mem : i ∈ A := by
      by_contra bad
      exact pos.ne' ((feasible_point h).outside i bad)
    rw [balance h i, lower_zero h i pos, upper_zero h i mem lt]
    simp
  · intro i one
    rw [balance h i, lower_zero h i (by rw [one]; exact zero_lt_one)]
    simpa using multiplier_nonneg h (.inr (.inl i))
  · intro i mem zero
    rw [balance h i, upper_zero h i mem (by rw [zero]; exact zero_lt_one)]
    simpa using multiplier_nonneg h (.inl i)

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

/-! # Persistency of integral coordinates of a fractional stable set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open Finset
open scoped Classical

variable {V : Type}

def mask (w : V → ℤ) (T : Finset V) (i : V) := if i ∈ T then w i else 0

variable [Fintype V]

def ones (x : V → ℚ) : Finset V := univ.filter fun i ↦ x i = 1

def core (x : V → ℚ) : Finset V := univ.filter fun i ↦ 0 < x i ∧ x i < 1

/-- One can fix all integral coordinates without losing the best
independent set value. The remaining optimum is priced by edges
entirely inside the fractional set. -/
structure CoreFacts (G : Graph V) (A : Finset V) (w : V → ℤ) (x : V → ℚ) : Prop where
  core_sub : core x ⊆ A
  ones_sub : ones x ⊆ A
  disjoint : Disjoint (ones x) (core x)
  supported : Supported G (core x) (mask w (core x))
  extend : ∀ S ⊆ core x, Independent G S → Independent G (ones x ∪ S)
  bound : ∀ Y ⊆ A, Independent G Y →
    (∑ i ∈ Y, w i) ≤ (∑ i ∈ ones x, w i) + ∑ i ∈ Y ∩ core x, w i
  value : profit w x = ((∑ i ∈ ones x, w i : ℤ) : ℚ) +
    ((∑ i ∈ core x, w i : ℤ) : ℚ) / 2

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

end

/-! # Integral and fractional coordinates of a stable set relaxation

Every positively priced edge either joins a zero to a one or has
both endpoints in the core. Thus restricting prices to the core
preserves every fractional vertex charge.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}
  {x : V → ℚ} {μ : V → V → ℚ} {i j : V}

@[simp] theorem mem_ones : i ∈ ones x ↔ x i = 1 := by simp [ones]

@[simp] theorem mem_core : i ∈ core x ↔ 0 < x i ∧ x i < 1 := by simp [core]

theorem Feasible.core_sub (h : Feasible G A x) : core x ⊆ A := by
  intro i hi
  exact by_contra fun hn ↦ ((mem_core.mp hi).1.ne' (h.outside i hn))

theorem Feasible.ones_sub (h : Feasible G A x) : ones x ⊆ A := by
  intro i hi
  by_contra hn
  exact zero_ne_one ((h.outside i hn).symm.trans (mem_ones.mp hi))

theorem disjoint_ones_core (x : V → ℚ) : Disjoint (ones x) (core x) :=
  disjoint_left.mpr fun _ hi hj ↦ (mem_core.mp hj).2.ne (mem_ones.mp hi)

theorem Feasible.extend (h : Feasible G A x) (S : Finset V) (sub : S ⊆ core x)
    (ind : Independent G S) : Independent G (ones x ∪ S) := by
  intro i hi j hj e
  have inside := union_subset h.ones_sub (sub.trans h.core_sub)
  have bound := h.edge i (inside hi) j (inside hj) e
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · linarith [mem_ones.mp hi, mem_ones.mp hj]
  · linarith [mem_ones.mp hi, (mem_core.mp (sub hj)).1]
  · linarith [(mem_core.mp (sub hi)).1, mem_ones.mp hj]
  exact ind hi hj e

theorem Feasible.out_core (h : Feasible G A x) (hi : i ∉ core x) : x i = 0 ∨ x i = 1 := by
  by_cases hz : x i = 0
  · exact .inl hz
  exact .inr ((h.upper i).eq_or_lt.resolve_right fun lt ↦
    hi (mem_core.mpr ⟨lt_of_le_of_ne (h.nonneg i) (Ne.symm hz),lt⟩))

theorem Prices.mate_core (p : Prices G A w x μ) (hi : i ∈ core x) (edge : μ i j ≠ 0 ∨ μ j i ≠ 0) :
    j ∈ core x := by
  obtain ⟨pos,small⟩ := mem_core.mp hi
  have tight : x i + x j = 1 := by
    rcases edge with e | e
    · exact p.tight i j (lt_of_le_of_ne (p.loads.nonneg i j) (Ne.symm e))
    rw [add_comm]
    exact p.tight j i (lt_of_le_of_ne (p.loads.nonneg j i) (Ne.symm e))
  exact mem_core.mpr ⟨by linarith,by linarith⟩

theorem Prices.core_supported (p : Prices G A w x μ) : Supported G (core x) (mask w (core x)) := by
  refine ⟨restrict μ (core x), ⟨?_,?_⟩, ?_⟩
  · intro i j
    exact ite_nonneg (p.loads.nonneg i j) le_rfl
  · intro i j hn
    unfold restrict at hn
    split at hn
    · rename_i he
      exact ⟨he.1,he.2,(p.loads.supported i j hn).2.2⟩
    contradiction
  intro i
  by_cases hi : i ∈ core x
  · rw [mask, ite_eq_left hi, ← p.fractional i (mem_core.mp hi).1 (mem_core.mp hi).2]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ core x
    · simp [restrict,hi,hj]
    have z : μ i j = 0 := by_contra fun e ↦ hj (p.mate_core hi (.inl e))
    have z' : μ j i = 0 := by_contra fun e ↦ hj (p.mate_core hi (.inr e))
    simp [restrict,hj,z,z']
  simp [mass, restrict, mask, hi]

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

/-! # The fractional part of the optimum

Replacing the fractional coordinates by halves preserves every
positively priced edge sum. The resulting objective is unchanged.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}
  {x : V → ℚ} {μ : V → V → ℚ}

theorem bit_profit (w : V → ℤ) (S : Finset V) :
    profit w (bit S) = ((∑ i ∈ S, w i : ℤ) : ℚ) := by
  simpa [profit,total] using bitSum (fun i ↦ (w i : ℚ)) S

theorem Prices.core_value (p : Prices G A w x μ) (h : Feasible G A x) :
    profit w x = ((∑ i ∈ ones x, w i : ℤ) : ℚ) + ((∑ i ∈ core x, w i : ℤ) : ℚ) / 2 := by
  let b := fun i ↦ x i - (bit (ones x) i + bit (core x) i / 2)
  have vanish (i) (hi : i ∉ core x) : b i = 0 := by
    rcases h.out_core hi with hz | hz <;> simp [b, bit, hz]
  have inner (i) (hi : i ∈ core x) : b i = x i - 1/2 := by
    have hn := disjoint_right.mp (disjoint_ones_core x) hi
    simp only [b, bit, ite_eq_right hn, ite_eq_left hi, zero_add]
  have zero : profit w b = 0 := by
    calc
      _ = ∑ i, mass μ i * b i := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ core x
        · rw [p.fractional i (mem_core.mp hi).1 (mem_core.mp hi).2]
        simp [vanish i hi]
      _ = 0 := by
        rw [chargeSum]
        refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
        by_cases e : μ i j = 0
        · rw [e,zero_mul]
        apply mul_eq_zero_of_right
        by_cases hi : i ∈ core x
        · rw [inner i hi, inner j (p.mate_core hi (.inl e))]
          linarith [p.tight i j (lt_of_le_of_ne (p.loads.nonneg i j) (Ne.symm e))]
        have hj : j ∉ core x := fun hj ↦ hi (p.mate_core hj (.inr e))
        rw [vanish i hi,vanish j hj,zero_add]
  rw [← bit_profit, ← bit_profit, ← sub_eq_zero]
  simpa only [profit, b, mul_sub, mul_add, ← mul_div_assoc, sum_sub_distrib, sum_add_distrib,
    ← sum_div] using zero

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

/-! # Persistency on the integral coordinates

Against an independent set outside the core, the ones collect at
least as much mass on each priced edge. Lower and upper bound prices
can only improve the comparison in favor of the ones.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Stable.Relax

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}
  {x : V → ℚ} {μ : V → V → ℚ} {Z : Finset V}

private theorem compare_vertex (p : Prices G A w x μ) (h : Feasible G A x)
    (sub : Z ⊆ A) (off : ∀ i ∈ Z, i ∉ core x) (i : V) :
    (w i : ℚ) * (bit Z i - bit (ones x) i) ≤ mass μ i * (bit Z i - bit (ones x) i) := by
  by_cases one : x i = 1
  · apply mul_le_mul_of_nonpos_right (p.one i one)
    by_cases hi : i ∈ Z <;> simp [bit, one, hi]
  by_cases hi : i ∈ Z
  · have hz := (h.out_core (off i hi)).resolve_right one
    simpa [bit,hi,one] using p.zero i (sub hi) hz
  simp [bit,hi,one]

private theorem compare_edge (p : Prices G A w x μ) (h : Feasible G A x)
    (off : ∀ i ∈ Z, i ∉ core x) (ind : Independent G Z)
    (i j : V) (e : μ i j ≠ 0) :
    bit Z i - bit (ones x) i + (bit Z j - bit (ones x) j) ≤ 0 := by
  by_cases hi : i ∈ core x
  · have hj := p.mate_core hi (.inl e)
    have zi : i ∉ Z := fun hz ↦ off i hz hi
    have zj : j ∉ Z := fun hz ↦ off j hz hj
    simp [bit,zi,zj,(mem_core.mp hi).2.ne,(mem_core.mp hj).2.ne]
  have upper : bit Z i + bit Z j ≤ 1 := by
    by_cases zi : i ∈ Z
    · have zj : j ∉ Z := fun hz ↦ ind zi hz (p.loads.supported i j e).2.2
      simp [bit,zi,zj]
    by_cases zj : j ∈ Z <;> simp [bit,zi,zj]
  have tight := p.tight i j (lt_of_le_of_ne (p.loads.nonneg i j) (Ne.symm e))
  have paid : bit (ones x) i + bit (ones x) j = 1 := by
    rcases h.out_core hi with hz | hz
    · simp [bit,hz,show x j = 1 by linarith]
    simp [bit,hz,show x j = 0 by linarith]
  linarith

theorem Prices.core_bound (p : Prices G A w x μ) (h : Feasible G A x)
    (Y : Finset V) (sub : Y ⊆ A) (ind : Independent G Y) :
    (∑ i ∈ Y, w i) ≤ (∑ i ∈ ones x, w i) + ∑ i ∈ Y ∩ core x, w i := by
  let Z := Y \ core x
  have inside : Z ⊆ Y := sdiff_subset
  have off : ∀ i ∈ Z, i ∉ core x := fun _ hi ↦ (mem_sdiff.mp hi).2
  have free : Independent G Z := fun _ hi _ hj ↦ ind (inside hi) (inside hj)
  have le : profit w (bit Z) - profit w (bit (ones x)) ≤ 0 := by
    unfold profit
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (sum_le_sum fun i _ ↦ compare_vertex p h (inside.trans sub) off i).trans ?_
    rw [chargeSum]
    refine sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ ?_
    by_cases e : μ i j = 0
    · rw [e,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (p.loads.nonneg i j) (compare_edge p h off free i j e)
  rw [bit_profit,bit_profit,sub_nonpos] at le
  have z : ∑ i ∈ Z, w i ≤ ∑ i ∈ ones x, w i := by exact_mod_cast le
  have sep : Disjoint Z (Y ∩ core x) :=
    disjoint_left.mpr fun i hi hj ↦ off i hi (mem_inter.mp hj).2
  have cover : Z ∪ (Y ∩ core x) = Y := by simp [Z]
  calc
    _ = (∑ i ∈ Z, w i) + ∑ i ∈ Y ∩ core x, w i := by rw [← sum_union sep, cover]
    _ ≤ _ := add_le_add_left z _

theorem persistent :
    ∀ {V : Type} [Fintype V] (G : Graph V) (A : Finset V) (w : V → ℤ)
      (x : V → ℚ) (μ : V → V → ℚ),
      Optimal G A w x → Prices G A w x μ → CoreFacts G A w x := by
  intro V _ G A w x μ opt p
  have h := opt.toFeasible
  exact ⟨h.core_sub,h.ones_sub,disjoint_ones_core x,p.core_supported,h.extend,
    p.core_bound h,p.core_value h⟩

end GroupOptimization.DeltaModularIP.Shared.Stable.Relax

/-! # Branching on a prescribed pattern in a touched vertex set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset
open scoped Classical

variable {V : Type} (G : Graph V) (A B P : Finset V)

/-- Discard the touched vertices and all neighbors of the selected pattern. -/
def remainder := A.filter fun v ↦ v ∉ B ∧ ∀ u ∈ P, ¬ G.adj u v

structure BranchFacts : Prop where
  sub : remainder G A B P ⊆ A \ B
  extend : ∀ S ⊆ remainder G A B P, Independent G S →
    P ∪ S ⊆ A ∧ Independent G (P ∪ S) ∧ Disjoint P S
  restrict : ∀ Y ⊆ A, Independent G Y → Y ∩ B = P →
    Y \ P ⊆ remainder G A B P ∧ Independent G (Y \ P)
  pack : ∀ {r : ℕ}, Pack G A (r+1) → Odd G B → Pack G (remainder G A B P) r

end GroupOptimization.DeltaModularIP.Shared.Stable

end

/-! # Set operations and weights on numbered vertices -/

namespace GroupOptimization.DeltaModularIP.Shared.Stable

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {A B : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}

theorem bits_mask {m : ℕ} (S : Finset (Fin m)) : (Numbering.fin m).bits S = Value.mask S := by
  refine congrArg (Value.vec m) ?_
  funext j
  apply congrArg Value.bit
  apply congrArg (@decide (j ∈ S))
  exact Subsingleton.elim _ _

theorem subsetCode (left : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (right : SP E (fun i ↦ (Numbering.fin (n i)).bits (B i))) :
    SP E (fun i ↦ .bit (decide (A i ⊆ B i))) := by
  simp_rw [bits_mask] at left right
  exact left.subset right

theorem unionCode (left : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (right : SP E (fun i ↦ (Numbering.fin (n i)).bits (B i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (A i ∪ B i)) := by
  simp_rw [bits_mask] at left right ⊢
  exact left.union right

theorem interCode (left : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i)))
    (right : SP E (fun i ↦ (Numbering.fin (n i)).bits (B i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (A i ∩ B i)) := by
  simp_rw [bits_mask] at left right ⊢
  exact left.inter right

theorem maskCode (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).weights (Relax.mask (w i) (A i))) := by
  simp_rw [bits_mask] at bits
  change SP E (fun i ↦ Value.integerVector (w i)) at weights
  change SP E (fun i ↦ Value.integerVector (Relax.mask (w i) (A i)))
  unfold Value.integerVector Value.rats
  refine bits.len.vec fun D l j ↦ ?_
  refine (((bits.pull l).mem j).ite ((weights.pull l).get (i := fun i ↦ i.2) j)
    (Run.zeroQ D)).congr fun i ↦ ?_
  by_cases h : i.2 ∈ A i.1 <;> simp [Relax.mask, h]

theorem profitCode (weights : SP E (fun i ↦ (Numbering.fin (n i)).weights (w i)))
    (bits : SP E (fun i ↦ (Numbering.fin (n i)).bits (A i))) :
    SP E (fun i ↦ .rat (∑ j ∈ A i, w i j : ℤ)) := by
  have masked : SP E (fun i ↦ Value.integerVector (Relax.mask (w i) (A i))) :=
    maskCode weights bits
  unfold Value.integerVector Value.rats at masked
  exact masked.sumQArray.congr fun i ↦ by simp [Relax.mask]

end GroupOptimization.DeltaModularIP.Shared.Stable
