import GroupOptimization.Assembly.Branch
import GroupOptimization.DeltaModularIP.Shared.Gain.Complement
import GroupOptimization.Elementary.Unrooted
import GroupOptimization.GroupConstrainedIP.Lemmas.Traces.Data
import GroupOptimization.GroupConstrainedIP.SignedDecomposition
import GroupOptimization.Statements.BrambleWall
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.UpperLower.Basic

/-!
# From an integral packing limit to a fractional bound

A nonempty finite vertex set with a successor at every vertex
contains a directed cycle. This presentation allows extra vertices,
repeated cycles in a fractional packing, and loops in the ambient graph.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset BrambleWall LinkageWall

variable {V : Type}

/-- Every vertex in the nonempty set has a successor in it. -/
def Live (D : Digraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∃ y ∈ S, D.Adj x y

def Limit (P : Finset V → Prop) (k : ℕ) : Prop :=
  ∀ n : ℕ, ∀ f : Fin n → Finset V, (∀ i, P (f i)) →
    Pairwise (fun i j ↦ Disjoint (f i) (f j)) → n ≤ k

def Load {ι : Type} [Fintype ι] [DecidableEq V] (f : ι → Finset V)
    (w : ι → ℝ) (u : ℝ) : Prop :=
  ∀ v, (∑ i, if v ∈ f i then w i else 0) ≤ u

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Circulations as positive kernel words

The interface records only the binary feasible sets. It covers parallel
arcs, loops, any set of allowed labels, and an equation matrix with
redundant rows.
-/


/-!
# Fractional packing for ordered potentials

After contraction, sources and sinks bound the number of pairs on
which total increase must be measured. The occurrence constraint
concerns full occurrences, allowing several compared pairs at once.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain

variable {V ι E : Type} [Preorder V] (occ : E → Finset V)

def Straddles (S : Finset V) (U : Set V) : Prop :=
  (∃ x ∈ S, x ∈ U) ∧ (∃ x ∈ S, x ∉ U)

def UpCut (U : Set V) : Prop :=
  IsUpperSet U ∧ U.Nonempty ∧ Uᶜ.Nonempty

def CutLimit (k : ℕ) : Prop :=
  ∀ n : ℕ, ∀ U : Fin n → Set V, (∀ i, UpCut (U i)) →
    (∀ e i j, Straddles (occ e) (U i) → Straddles (occ e) (U j) → i = j) → n ≤ k

def Extremes (V : Type) [Preorder V] (k : ℕ) : Prop :=
  ∃ A B : Finset V, A.card ≤ k ∧ B.card ≤ k ∧
    ∀ x : V, (∃ a ∈ A, a ≤ x) ∧ (∃ b ∈ B, x ≤ b)

def Increases (g : V → ℤ) : Prop :=
  Monotone g ∧ ∃ x y, x ≤ y ∧ g x < g y

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Distributing a packing among regions

A region contains some supports, is crossed by others, and misses
the remaining ones. For a tree these regions may be the descendant
label sets and the whole ground set. The abstract reduction does not
need laminarity.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Finset Gain
open scoped Classical

variable {V : Type} [DecidableEq V]

def Crosses (S B : Finset V) : Prop := (S ∩ B).Nonempty ∧ ¬ S ⊆ B

def Central (R : Finset (Finset V)) (B S : Finset V) : Prop :=
  S ⊆ B ∧ ∀ A ∈ R, A ⊂ B → ¬ S ⊆ A

variable {N n h e : ℕ}

/-- Which original labels carry nonzero entries of a lifted vector. -/
def active (π : Fin N → Fin n) (y : Fin n → ℝ) : Finset (Fin N) :=
  univ.filter (fun i ↦ y (π i) ≠ 0)

/-- Vanishing of at most three boundary coordinates allows restriction
of the projected vector to the region without leaving the kernel. -/
def Separated (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (π : Fin N → Fin n) (B : Finset (Fin N)) (J : Finset (Fin n)) : Prop :=
  ∀ y : Fin n → ℝ, realMatrix E *ᵥ y = 0 → (∀ j ∈ J, y j = 0) →
    realMatrix T *ᵥ (fun i ↦ if i ∈ B then y (π i) else 0) = 0

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Local displays of circuits meeting a region

Only the ability to lift disjoint solutions and read active coordinates
is relevant for packing. The three kinds of display can use different
numbers of auxiliary vertices and occurrences.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Gain Matrix
open scoped Classical

variable {n : ℕ} (k : ℕ) (P : (Fin n → ℝ) → Prop)

/-- A live set in the graph of consecutive arcs is charged to active
coordinates. Several arcs may be charged to the same coordinate. -/
def GraphDisplay : Prop :=
  ∃ (a : ℕ) (D : Digraph (Fin a)) (tag : Fin a → Fin n), Limit (Live D) k ∧
    ∀ y, P y → ∃ S : Finset (Fin a), Live D S ∧ ∀ j ∈ S, y (tag j) ≠ 0

/-- At rank at most five, the readings of a signed column on
independent rows give at most 3^5 oriented types.
Admissible supports are closed under replacing a type by another copy. -/
def TypeDisplay : Prop :=
  ∃ (a : ℕ) (τ : Fin a → Fin 243) (Q : Finset (Fin a) → Prop) (tag : Fin a → Fin n),
    Limit Q k ∧ (∀ S, Q S → ∀ R, S.image τ ⊆ R.image τ → Q R) ∧
    ∀ y, P y → ∃ S, Q S ∧ ∀ j ∈ S, y (tag j) ≠ 0

/-- Occurrences can be edges or whole triples. Each difference on a
single occurrence is controlled by one coordinate of the lift. -/
def OrderDisplay : Prop :=
  ∃ (a b : ℕ) (_ : Preorder (Fin a)) (occ : Fin b → Finset (Fin a))
    (tag : Fin b → Fin a → Fin a → Fin n),
    CutLimit occ (k+1) ∧ Extremes (Fin a) (k+1) ∧
    ∀ y, P y → ∃ g : Fin a → ℤ, Increases g ∧
      ∀ e, ∀ i ∈ occ e, ∀ j ∈ occ e, (g j : ℝ) - g i ≤ |y (tag e i j)|

/-- First discard exceptional incident sides. There are at most k of
them and each side contributes at most three trace coordinates. -/
def LocalDisplay : Prop :=
  ∃ Z : Finset (Fin n), Z.card ≤ 3*k ∧
    let Q := fun y ↦ P y ∧ ∀ j ∈ Z, y j = 0
    GraphDisplay k Q ∨ TypeDisplay k Q ∨ OrderDisplay k Q

def LimitedLoad (P : (Fin n → ℝ) → Prop) (L B : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (g : ι → Fin n → ℝ) (w : ι → ℝ), (∀ i, P (g i)) →
    (∀ i, 0 ≤ w i) → (∀ i j, g i j = 0 ∨ |g i j| = 1) →
    (∀ j, (∑ i, if g i j = 0 then 0 else w i) ≤ L) → (∑ i, w i) ≤ B

variable {N h e : ℕ}

def LocalCircuit (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (π : Fin N → Fin n) (F : Finset (Fin N)) (R : Finset (Finset (Fin N)))
    (B : Finset (Fin N)) (y : Fin n → ℝ) : Prop :=
  realMatrix E *ᵥ y = 0 ∧ Central R B (active π y) ∧
    ∃ x, PositiveCircuit T F x ∧ y ∘ π = realGain x

/-- What remains to be obtained from the signed tree for positive
packing. Only limits on integral packings occur in the local data. -/
def RegionDisplays : Prop :=
  ∀ {N h k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)),
    T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row → PackLimit T F k →
    ∃ (n e : ℕ) (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n)
      (R : Finset (Finset (Fin N))), Coupled T E π ∧ univ ∈ R ∧
      ∀ B ∈ R, (∃ J, J.card ≤ 3 ∧ Separated T E π B J) ∧
        LocalDisplay k (LocalCircuit T E π F R B)

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Deleting vertices and extending disjoint packings

These estimates apply to arbitrary finite sets. A set removed by a
vertex deletion contributes its weight to the load at some deleted
vertex. A packing that avoids a specified member of the family can
be extended by that member.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

/-- Restricting the index set of nonnegative weights preserves the load bound. -/
theorem Load.restrict {V ι : Type} [DecidableEq V] [Fintype ι]
    {f : ι → Finset V} {w : ι → ℝ} {u : ℝ} (load : Load f w u)
    (nn : ∀ i, 0 ≤ w i) (A : Finset ι) :
    Load (fun i : A ↦ f i) (fun i : A ↦ w i) u := by
  intro v
  let cost := fun i ↦ if v ∈ f i then w i else 0
  change (∑ i ∈ A.attach, cost i.val) ≤ u
  rw [sum_attach]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_).trans (load v)
  intro i _ _
  unfold cost
  split
  · exact nn i
  · exact le_rfl

/-- The mass lost upon deleting X is at most the total load on X. -/
theorem Load.deletion {V ι : Type} [DecidableEq V] [Fintype ι]
    {f : ι → Finset V} {w : ι → ℝ} {u : ℝ} (load : Load f w u)
    (nn : ∀ i, 0 ≤ w i) (X : Finset V) :
    (∑ i, w i) ≤ (∑ i ∈ univ.filter (fun i ↦ Disjoint (f i) X), w i) + X.card * u := by
  let cost := fun i v ↦ if v ∈ f i then w i else 0
  have pos (i v) : 0 ≤ cost i v := by
    unfold cost
    split
    · exact nn i
    · exact le_rfl
  have total : (∑ i, ∑ v ∈ X, cost i v) ≤ X.card * u := by
    rw [sum_comm]
    exact (sum_le_sum (s := X) (fun v _ ↦ load v)).trans_eq (by simp)
  refine le_trans ?_ (add_le_add le_rfl total)
  rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun v _ ↦ pos i v)
  · rename_i h
    obtain ⟨v, hv, hx⟩ := not_disjoint_iff.mp h
    rw [zero_add]
    have le := single_le_sum (f := cost i) (fun a _ ↦ pos i a) hx
    exact (ite_eq_left hv : cost i v = w i).symm.trans_le le

/-- Reserving one admissible set decreases the limit on packings
disjoint from it by one. -/
theorem Limit.beside {V : Type} {P : Finset V → Prop} {k : ℕ}
    (lim : Limit P (k + 1)) {S : Finset V} (hs : P S) :
    Limit (fun T ↦ P T ∧ Disjoint S T) k := by
  intro n f hf pw
  apply Nat.le_of_succ_le_succ
  apply lim (n + 1) (Fin.cons S f)
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hs
    | succ i => simpa using (hf i).1
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rename_i j
      simpa using (hf j).2
    · rename_i i
      simpa using (hf i).2.symm
    · rename_i i j
      simpa using pw (show i ≠ j from fun h ↦ hij (congrArg Fin.succ h))

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# The bramble of strong sets carrying a strict majority

Intersections are forced by the weight of the family. A packing
limit will be used only to show the hitting number is large.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset BrambleWall
open scoped Classical

variable {V ι : Type} [Fintype V] [Fintype ι] [DecidableEq V]
  (D : Digraph V) (f : ι → Finset V) (w : ι → ℝ)

def heavy : Finset (Finset V) :=
  univ.filter fun S ↦ SimpleIsStronglyConnectedSet D S ∧
    (∑ i, w i) < 2 * ∑ i ∈ univ.filter (fun i ↦ f i ⊆ S), w i

theorem mem_heavy {S : Finset V} : S ∈ heavy D f w ↔
    SimpleIsStronglyConnectedSet D S ∧
      (∑ i, w i) < 2 * ∑ i ∈ univ.filter (fun i ↦ f i ⊆ S), w i := by
  simp only [heavy,mem_filter,mem_univ,true_and]

variable {D f w}

theorem heavy_bramble (strong : ∀ i, SimpleIsStronglyConnectedSet D (f i))
    (nn : ∀ i, 0 ≤ w i) : SimpleIsIntersectingBramble D (heavy D f w) := by
  refine ⟨fun S h ↦ ((mem_heavy _ _ _).mp h).1,?_⟩
  intro S hS T hT
  have a := ((mem_heavy _ _ _).mp hS).2
  have b := ((mem_heavy _ _ _).mp hT).2
  by_contra empty
  have sep : Disjoint (univ.filter fun i ↦ f i ⊆ S) (univ.filter fun i ↦ f i ⊆ T) := by
    intro A h₁ h₂ i hi
    obtain ⟨v,hv⟩ := (strong i).1
    exact (empty ⟨v,mem_inter.mpr
      ⟨(mem_filter.mp (h₁ hi)).2 hv,(mem_filter.mp (h₂ hi)).2 hv⟩⟩).elim
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ
      ((univ.filter fun i ↦ f i ⊆ S) ∪ (univ.filter fun i ↦ f i ⊆ T)))
    (f := w) (fun i _ _ ↦ nn i)
  rw [sum_union sep] at le
  linarith

/-- A maximal strong set in the complement of X isolates all surviving
members it meets. No partition into all components is required. -/
theorem maximal_strong
    (join : ∀ {S T : Finset V}, SimpleIsStronglyConnectedSet D S →
      SimpleIsStronglyConnectedSet D T → (S ∩ T).Nonempty →
      SimpleIsStronglyConnectedSet D (S ∪ T))
    {A X : Finset V} (strong : SimpleIsStronglyConnectedSet D A) (free : Disjoint A X) :
    ∃ S : Finset V, SimpleIsStronglyConnectedSet D S ∧ Disjoint S X ∧ A ⊆ S ∧
      ∀ T : Finset V, SimpleIsStronglyConnectedSet D T → Disjoint T X →
        T ⊆ S ∨ Disjoint S T := by
  let C := univ.filter (fun S : Finset V ↦
    SimpleIsStronglyConnectedSet D S ∧ Disjoint S X ∧ A ⊆ S)
  have mem (S) : S ∈ C ↔ SimpleIsStronglyConnectedSet D S ∧ Disjoint S X ∧ A ⊆ S := by
    simp [C]
  obtain ⟨S,hS,maximal⟩ := C.exists_max_image card ⟨A,(mem A).mpr ⟨strong,free,le_rfl⟩⟩
  obtain ⟨hs,ds,sub⟩ := (mem S).mp hS
  refine ⟨S,hs,ds,sub,?_⟩
  intro T ht dt
  by_cases h : Disjoint S T
  · exact Or.inr h
  obtain ⟨v,vs,vt⟩ := not_disjoint_iff.mp h
  have union := join hs ht ⟨v,mem_inter.mpr ⟨vs,vt⟩⟩
  have inC := (mem (S ∪ T)).mpr ⟨union,disjoint_union_left.mpr ⟨ds,dt⟩,
    sub.trans subset_union_left⟩
  have eq : S = S ∪ T := eq_of_subset_of_card_le subset_union_left (maximal _ inC)
  exact Or.inl (subset_union_right.trans eq.ge)

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Restriction to a subfamily with smaller packing number -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset BrambleWall

variable {V ι : Type} [DecidableEq V] [Fintype ι]
  {D : Digraph V} {P : Finset V → Prop} {k t : ℕ}
  {f : ι → Finset V} {w : ι → ℝ}

/-- In the induction we retain the ambient digraph and its bramble
threshold. The admissible family of supports can shrink at each call. -/
def FamilyBound (D : Digraph V) (k b : ℕ) : Prop :=
  ∀ (P : Finset V → Prop), Limit P k → ∀ {ι : Type} [Fintype ι]
    (f : ι → Finset V) (w : ι → ℝ), (∀ i, P (f i)) →
    (∀ i, SimpleIsStronglyConnectedSet D (f i)) →
    (∀ i, 0 ≤ w i) → Load f w 1 → ∑ i, w i ≤ (b : ℝ)

theorem beside_bound (prev : FamilyBound D k t) (lim : Limit P (k+1)) (adm : ∀ i, P (f i))
    (strong : ∀ i, SimpleIsStronglyConnectedSet D (f i))
    (nn : ∀ i, 0 ≤ w i) (load : Load f w 1) (I : Finset ι)
    (x : ι) (sep : ∀ i ∈ I, Disjoint (f x) (f i)) :
    ∑ i ∈ I, w i ≤ (t : ℝ) := by
  rw [← sum_coe_sort]
  exact prev _ (lim.beside (adm x)) _ _ (fun i ↦ ⟨adm i,sep i i.property⟩)
    (fun i ↦ strong i) (fun i ↦ nn i) (load.restrict nn I)

theorem empty_bound (D : Digraph V) : FamilyBound D 0 1 := by
  intro P lim ι _ f w adm _ _ _
  have : IsEmpty ι := by
    refine ⟨fun i ↦ ?_⟩
    have := lim 1 (fun _ ↦ f i) (fun _ ↦ adm i)
      (fun x y ne ↦ (ne (Subsingleton.elim x y)).elim)
    omega
  simp

/-- If two groups of surviving indices are separated, each can be
tested against a single member of the other. -/
theorem no_split (prev : FamilyBound D k t) (lim : Limit P (k+1)) (adm : ∀ i, P (f i))
    (strong : ∀ i, SimpleIsStronglyConnectedSet D (f i))
    (nn : ∀ i, 0 ≤ w i) (load : Load f w 1) (I : Finset ι)
    (large : 2 * (t : ℝ) < ∑ i ∈ I, w i) (S : Finset V)
    (x : ι) (hx : f x ⊆ S)
    (either : ∀ i ∈ I, f i ⊆ S ∨ Disjoint S (f i)) : ∀ i ∈ I, f i ⊆ S := by
  intro y hy
  by_contra out
  have dy := ((either y hy).resolve_left out).symm
  have inside := beside_bound prev lim adm strong nn load
    (I.filter fun i ↦ f i ⊆ S) y (fun i hi ↦ dy.mono_right (mem_filter.mp hi).2)
  have outside := beside_bound prev lim adm strong nn load
    (I.filter fun i ↦ ¬ f i ⊆ S) x (fun i hi ↦
      ((either i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2).mono_left hx)
  have sum := sum_filter_add_sum_filter_not I (fun i ↦ f i ⊆ S) w
  linarith

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Strong subsets of live directed sets

To extend a simple path by an arc, stop at the earlier occurrence of
the new endpoint if there is one. Reachability is then closed under
arcs, and a smallest live subset must be strongly connected.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open BrambleWall DirectedPaths Finset

variable {V : Type} {D : Digraph V} {A B : Finset V} {x y z : V}

private def Joins (D : Digraph V) (A : Finset V) (x y : V) : Prop :=
  ∃ p : DirPath D, p.start = x ∧ p.finish = y ∧ ∀ w ∈ p.verts, w ∈ A

private theorem Joins.refl (D : Digraph V) (hx : x ∈ A) : Joins D A x x := by
  let p : DirPath D := ⟨⟨[x], by simp, by simp⟩, by simp⟩
  exact ⟨p, rfl, rfl, by simpa [p]⟩

private theorem Joins.step (h : Joins D A x y) (e : D.Adj y z) (hz : z ∈ A) :
    Joins D A x z := by
  obtain ⟨p, rfl, rfl, inside⟩ := h
  by_cases seen : z ∈ p.verts
  · obtain ⟨s, t, repr⟩ := List.append_of_mem seen
    have pre : s ++ [z] <+: p.verts := ⟨t, by simp [repr]⟩
    let q : DirPath D :=
      ⟨⟨s ++ [z], by simp, p.chain.prefix pre⟩, pre.nodup p.nodup⟩
    refine ⟨q, ?_, List.getLast_append_singleton s, fun w hw ↦ inside w (pre.subset hw)⟩
    change (s ++ [z]).head _ = p.verts.head _
    have eq : p.verts = (s ++ [z]) ++ t := by simp [repr]
    apply Option.some.inj
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, eq]
    simp [List.head?_append]
  · have ch : (p.verts ++ [z]).IsChain D.Adj := by
      apply p.chain.append (by simp)
      simpa [List.getLast?_eq_some_getLast p.nonempty, DirPath.finish, DirWalk.finish] using e
    have nd : (p.verts ++ [z]).Nodup := by
      exact List.nodup_append'.mpr ⟨p.nodup, by simp, by simpa using seen⟩
    let q : DirPath D := ⟨⟨_, by simp, ch⟩, nd⟩
    refine ⟨q, List.head_append_of_ne_nil p.nonempty, List.getLast_append_singleton _, ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact inside w hw
    · rwa [List.mem_singleton.mp hw]

private theorem Joins.trans (h : Joins D A x y) (k : Joins D A y z) : Joins D A x z := by
  obtain ⟨p, rfl, rfl, inside⟩ := k
  have ch : p.verts.IsChain (fun u v ↦ D.Adj u v ∧ v ∈ A) :=
    p.chain.imp_of_mem_imp fun _ v _ hv e ↦ ⟨e, inside v hv⟩
  exact ch.induction (Joins D A x) p.verts (fun _ _ e prev ↦ prev.step e.1 e.2)
    (fun _ ↦ h) p.finish (List.getLast_mem _)

private theorem Joins.mono (h : Joins D A x y) (le : A ⊆ B) : Joins D B x y := by
  obtain ⟨p, start, finish, inside⟩ := h
  exact ⟨p, start, finish, fun w hw ↦ le (inside w hw)⟩

theorem strong_core {V : Type} [Fintype V] [DecidableEq V]
    {D : Digraph V} {A : Finset V} (h : Live D A) :
    ∃ S ⊆ A, Live D S ∧ SimpleIsStronglyConnectedSet D S := by
  classical
  let choices := A.powerset.filter (Live D)
  obtain ⟨S, hS, best⟩ := choices.exists_min_image Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, h⟩⟩
  obtain ⟨sub, live⟩ := mem_filter.mp hS
  have le := mem_powerset.mp sub
  refine ⟨S, le, live, live.1, ?_⟩
  intro u hu v hv
  let R := S.filter (Joins D S u)
  have rs : R ⊆ S := filter_subset ..
  have hr : Live D R := by
    refine ⟨⟨u, mem_filter.mpr ⟨hu, Joins.refl D hu⟩⟩, ?_⟩
    intro w hw
    obtain ⟨p, path⟩ := mem_filter.mp hw
    obtain ⟨j, hj, e⟩ := live.2 w p
    exact ⟨j, mem_filter.mpr ⟨hj, path.step e hj⟩, e⟩
  have eq := eq_of_subset_of_card_le rs (best R (mem_filter.mpr
    ⟨mem_powerset.mpr (rs.trans le), hr⟩))
  have vr : v ∈ R := eq.symm ▸ hv
  exact (mem_filter.mp vr).2

theorem strong_union {V : Type} [Fintype V] [DecidableEq V]
    {D : Digraph V} {A B : Finset V}
    (ha : SimpleIsStronglyConnectedSet D A) (hb : SimpleIsStronglyConnectedSet D B)
    (hi : (A ∩ B).Nonempty) : SimpleIsStronglyConnectedSet D (A ∪ B) := by
  obtain ⟨w, hw⟩ := hi
  obtain ⟨wa, wb⟩ := mem_inter.mp hw
  have joins (v) (hv : v ∈ A ∪ B) : Joins D (A ∪ B) v w ∧ Joins D (A ∪ B) w v := by
    rcases mem_union.mp hv with h | h
    · exact ⟨Joins.mono (ha.2 v h w wa) subset_union_left,
        Joins.mono (ha.2 w wa v h) subset_union_left⟩
    · exact ⟨Joins.mono (hb.2 v h w wb) subset_union_right,
        Joins.mono (hb.2 w wb v h) subset_union_right⟩
  exact ⟨⟨w, mem_union_left _ wa⟩, fun u hu v hv ↦ (joins u hu).1.trans (joins v hv).2⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Disjoint live rows in a subdivided cylindrical wall

Use every path replacing a horizontal arc, including the split arc at
an interior crossing. Omit the final vertex of each path from its own
contribution. It occurs as the first vertex of a path leaving that nail.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset DirectedPaths LinkageWall

variable {V : Type} {D : Digraph V} {q : ℕ}

/-- Advance to the other half of a crossing, or to the next column. -/
private theorem horizontal (a : WallVert q) :
    ∃ b : WallVert q, b.1.1 = a.1.1 ∧ (CylindricalWall q).Adj a b := by
  obtain ⟨⟨i, j⟩, k⟩ := a
  by_cases h : k.val = lastHalf i
  · let t : Fin (2 * q) := ⟨(j.val + 1) % (2 * q), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    refine ⟨inNail (i, t), rfl, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ?_, rfl⟩⟩
    exact congrArg (fun u ↦ (⟨(i, j), u⟩ : WallVert q)) (Fin.ext h)
  · have hk : k.val < lastHalf i + 1 := k.isLt
    exact ⟨⟨(i, j), ⟨k.val + 1, by dsimp; omega⟩⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩

private theorem step (P : DirPath D) {x : V} (hx : x ∈ P.verts.dropLast) :
    ∃ y ∈ P.verts, D.Adj x y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_dropLast]
  rw [List.length_dropLast] at hi
  have h : i + 1 < P.verts.length := by omega
  exact ⟨_, List.getElem_mem h, P.chain.getElem i h⟩

variable (W : WallSubdivision D q) {i j : Fin q}

private def ringSet (i : Fin q) : Set V := {x |
  ∃ a b : WallVert q, a.1.1 = i ∧ b.1.1 = i ∧
    ∃ e : (CylindricalWall q).Adj a b, x ∈ (W.arcPath e).verts.dropLast}

private theorem nail_mem {a : WallVert q} (ha : a.1.1 = i) :
    W.branch a ∈ ringSet W i := by
  obtain ⟨b, hb, e⟩ := horizontal a
  refine ⟨a, b, ha, hb.trans ha, e, ?_⟩
  have len := W.positiveLength e
  have pos : 0 < (W.arcPath e).verts.dropLast.length := by
    rw [List.length_dropLast]
    omega
  refine List.mem_iff_getElem.mpr ⟨0, pos, ?_⟩
  rw [List.getElem_dropLast, List.getElem_zero]
  exact (W.endpoints e).1

private theorem ring_step {x : V} (hx : x ∈ ringSet W i) :
    ∃ y ∈ ringSet W i, D.Adj x y := by
  obtain ⟨a, b, ha, hb, e, he⟩ := hx
  obtain ⟨y, hy, adj⟩ := step (W.arcPath e) he
  refine ⟨y, ?_, adj⟩
  rw [← List.dropLast_append_getLast (W.arcPath e).nonempty, List.mem_append,
    List.mem_singleton] at hy
  rcases hy with hy | hy
  · exact ⟨a, b, ha, hb, e, hy⟩
  rw [hy.trans (W.endpoints e).2]
  exact nail_mem W hb

private theorem classify {a b : WallVert q} {e : (CylindricalWall q).Adj a b}
    {x : V} (hx : x ∈ (W.arcPath e).verts.dropLast) :
    x = W.branch a ∨ x ∈ (W.arcPath e).verts.tail.dropLast := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  cases k with
  | zero =>
    left
    rw [List.getElem_dropLast, List.getElem_zero]
    exact (W.endpoints e).1
  | succ k =>
    right
    rw [← List.tail_dropLast]
    exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_tail]; omega, by simp⟩

private theorem ring_disjoint (hij : i ≠ j) : Disjoint (ringSet W i) (ringSet W j) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, b, ha, _, e, he⟩ ⟨c, d, hc, _, f, hf⟩
  have ne : a ≠ c := fun eq ↦ hij (ha.symm.trans (eq ▸ hc))
  rcases classify W he with h | h <;> rcases classify W hf with k | k
  · exact ne (W.branch.injective (h.symm.trans k))
  · exact W.avoidsBranch f a (h ▸ k)
  · exact W.avoidsBranch e c (k ▸ h)
  · exact W.disjointInteriors e f (fun eq ↦ ne (congrArg Prod.fst eq)) h k

theorem wallRings :
    open BrambleWall in
    ∀ {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} {D : Digraph V},
      2 ≤ q → WallSubdivision D q →
        ∃ f : Fin q → Finset V, (∀ i, Live D (f i)) ∧
          Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  classical
  intro V _ _ q D hq W
  refine ⟨fun i ↦ (ringSet W i).toFinset, ?_, ?_⟩
  · intro i
    let a := inNail (i, (⟨0, by omega⟩ : Fin (2 * q)))
    refine ⟨⟨W.branch a, Set.mem_toFinset.mpr (nail_mem W rfl)⟩, ?_⟩
    intro x hx
    obtain ⟨y, hy, adj⟩ := ring_step W (Set.mem_toFinset.mp hx)
    exact ⟨y, Set.mem_toFinset.mpr hy, adj⟩
  · exact fun _ _ hij ↦ Set.disjoint_toFinset.mpr (ring_disjoint W hij)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# The bramble hitting number

Each deletion of fewer than t vertices leaves a majority of the
weight. If the remaining weight also exceeds twice the previous
induction bound, it lies in one strong component.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset BrambleWall

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
  {D : Digraph V} {P : Finset V → Prop} {k b t : ℕ}
  {f : ι → Finset V} {w : ι → ℝ}

theorem heavy_hitting (prev : FamilyBound D k b) (lim : Limit P (k+1)) (adm : ∀ i, P (f i))
    (strong : ∀ i, SimpleIsStronglyConnectedSet D (f i))
    (nn : ∀ i, 0 ≤ w i) (load : Load f w 1)
    (large : 2 * (b : ℝ) + 2 * (t : ℝ) < ∑ i, w i) :
    SimpleHittingNumberGe (heavy D f w) t := by
  intro X hit
  by_contra! small
  let I := univ.filter (fun i ↦ Disjoint (f i) X)
  have remain : (∑ i, w i) ≤ (∑ i ∈ I, w i) + X.card := by
    simpa only [mul_one] using load.deletion nn X
  have hx : (X.card : ℝ) < t := by exact_mod_cast small
  have enough : 2 * (b : ℝ) < ∑ i ∈ I, w i := by linarith
  have hI : I.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at enough
    exact enough.not_ge (by positivity)
  obtain ⟨x,hx'⟩ := hI
  obtain ⟨S,hs,free,sub,all⟩ := maximal_strong strong_union (strong x) (mem_filter.mp hx').2
  have incl := no_split prev lim adm strong nn load I enough S x sub
    (fun i hi ↦ all _ (strong i) (mem_filter.mp hi).2)
  have le : (∑ i ∈ I, w i) ≤ ∑ i ∈ univ.filter (fun i ↦ f i ⊆ S), w i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi ↦ mem_filter.mpr ⟨mem_univ i,incl i hi⟩)
      (fun i _ _ ↦ nn i)
  have hS : S ∈ heavy D f w :=
    (mem_heavy _ _ _).mpr ⟨hs,by linarith [Nat.cast_nonneg (α := ℝ) b]⟩
  exact (hit S hS).ne_empty (disjoint_iff_inter_eq_empty.mp free)

/-- A single threshold for the ambient graph suffices throughout the
induction, including for subfamilies supported in proper regions. -/
theorem bounded_by_hitting (t k : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
      (∀ B, SimpleIsIntersectingBramble D B → ¬ SimpleHittingNumberGe B t) →
        FamilyBound D k b := by
  induction k with
  | zero => exact ⟨1,zero_lt_one,fun D _ ↦ empty_bound D⟩
  | succ k ih =>
    obtain ⟨b,hb,prev⟩ := ih
    refine ⟨2*b + 2*t,by omega,?_⟩
    intro V _ _ D avoid P lim ι _ f w adm strong nn load
    by_contra! large
    apply avoid _ (heavy_bramble strong nn)
    exact heavy_hitting (prev D avoid) lim adm strong nn load (by exact_mod_cast large)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Fractional packing of directed cycles using the earlier wall theorem -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset BrambleWall

theorem directedPacking :
    open LinkageWall in
    ∀ k : ℕ, ∃ b : ℕ, 0 < b ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (D : Digraph V), Limit (Live D) k → ∀ {ι : Type} [Fintype ι]
      (f : ι → Finset V) (w : ι → ℝ), (∀ i, Live D (f i)) →
        (∀ i, 0 ≤ w i) → Load f w 1 → ∑ i, w i ≤ (b : ℝ) := by
  intro k
  obtain ⟨h,_,_,wall⟩ := Elementary.unrooted.{0}
  obtain ⟨b,hb,bound⟩ := bounded_by_hitting (Elementary.tower h (k+2)) k
  refine ⟨b,hb,?_⟩
  intro V _ _ D lim ι _ f w live nn load
  have prev := bound D (by
    intro B bramble hit
    obtain ⟨W⟩ := wall (k+2) (by omega) V D B bramble hit
    obtain ⟨g,hg,disj⟩ := wallRings (by omega) W
    have := lim _ g hg disj
    omega)
  choose g sub hg strong using fun i ↦ strong_core (live i)
  apply prev _ lim g w hg strong nn
  intro v
  refine (sum_le_sum (fun i _ ↦ ?_)).trans (load v)
  by_cases hi : v ∈ g i
  · simp [hi,sub i hi]
  simp only [ite_eq_right hi]
  split
  · exact nn i
  exact le_rfl

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Extracting a binary circulation from a live set of arcs

On a smallest live subset every choice of successors is a permutation,
since its image is itself live. Reindexing by this permutation equates
the outgoing and incoming flows of the indicator at each vertex.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain

theorem permuting_successors {ι : Type} [DecidableEq ι] {D : Digraph ι}
    {A : Finset ι} (h : Live D A) :
    ∃ S ⊆ A, S.Nonempty ∧ ∃ f : ι → ι, S.image f = S ∧ ∀ i ∈ S, D.Adj i (f i) := by
  classical
  let choices := A.powerset.filter (Live D)
  obtain ⟨S, hS, best⟩ := choices.exists_min_image Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, h⟩⟩
  obtain ⟨sub, live⟩ := mem_filter.mp hS
  have le := mem_powerset.mp sub
  let f (i : ι) := if hi : i ∈ S then (live.2 i hi).choose else i
  have step (i) (hi : i ∈ S) : f i ∈ S ∧ D.Adj i (f i) := by
    simp only [f, dite_eq_left hi]
    exact (live.2 i hi).choose_spec
  have range : S.image f ⊆ S := image_subset_iff.mpr fun i hi ↦ (step i hi).1
  have hr : Live D (S.image f) :=
    ⟨live.1.image f, fun i hi ↦ ⟨f i, mem_image_of_mem _ (range hi), (step i (range hi)).2⟩⟩
  have size := best (S.image f) (mem_filter.mpr ⟨mem_powerset.mpr (range.trans le), hr⟩)
  exact ⟨S, le, live.1, f, eq_of_subset_of_card_le range size, fun i hi ↦ (step i hi).2⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Supports of binary circulations

Each selected arc contributes positive inflow at its head. Balance gives
a selected outgoing arc there, even at a loop. The load on a label is
exactly the weighted sum of the corresponding binary coordinates.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain

variable {N h : ℕ} {F : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ}

/-- The labels selected by a word. -/
def used (x : Fin N → ℤ) := univ.filter (fun i ↦ x i ≠ 0)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Covering a finite preorder from above and below

A smallest coinitial set is an antichain of minimal elements. This
selects one representative of each minimal equivalence class, even
when the order is not antisymmetric. Duality gives the upper cover.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

private theorem lower_cover {V : Type} [Preorder V] [Fintype V] {k : ℕ}
    (lo : ∀ A : Finset V, (∀ x ∈ A, ∀ y, y ≤ x → x ≤ y) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) → A.card ≤ k) :
    ∃ A : Finset V, A.card ≤ k ∧ ∀ x, ∃ a ∈ A, a ≤ x := by
  classical
  let choices := (univ : Finset V).powerset.filter fun A ↦ ∀ x, ∃ a ∈ A, a ≤ x
  obtain ⟨A, hA, best⟩ := choices.exists_min_image card
    ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, fun x ↦ ⟨x, mem_univ x, le_rfl⟩⟩⟩
  have cover := (mem_filter.mp hA).2
  have anti : ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y := by
    intro x hx y hy le
    by_contra ne
    apply (card_erase_lt_of_mem hy).not_ge
    apply best
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), fun z ↦ ?_⟩
    obtain ⟨a, ha, haz⟩ := cover z
    by_cases eq : a = y
    · subst a
      exact ⟨x, mem_erase.mpr ⟨ne, hx⟩, le.trans haz⟩
    exact ⟨a, mem_erase.mpr ⟨eq, ha⟩, haz⟩
  refine ⟨A, lo A ?_ anti, cover⟩
  intro x hx y hy
  obtain ⟨a, ha, le⟩ := cover y
  rwa [← anti a ha x hx (le.trans hy)]

/-- Bounds on antichains of minimal and maximal elements suffice for
bounded lower and upper covers. -/
theorem extremes_of_antichains {V : Type} [Preorder V] [Fintype V] {k : ℕ}
    (lo : ∀ A : Finset V, (∀ x ∈ A, ∀ y, y ≤ x → x ≤ y) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) → A.card ≤ k)
    (hi : ∀ A : Finset V, (∀ x ∈ A, ∀ y, x ≤ y → y ≤ x) →
      (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) → A.card ≤ k) : Extremes V k := by
  obtain ⟨A, ha, lower⟩ := lower_cover lo
  obtain ⟨B, hb, upper⟩ := lower_cover (V := Vᵒᵈ) (k := k) fun B maximal anti ↦
    hi B maximal fun x hx y hy le ↦ (anti y hy x hx le).symm
  exact ⟨A, B, ha, hb, fun x ↦ ⟨lower x, upper x⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Packing for circulation kernels, with an arbitrary allowed support -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain

variable {N h k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {F : Finset (Fin N)}

/-- Disjoint auxiliary sets give disjoint positive words if each
can be lifted using only labels from its own set. -/
theorem limit_of_lifts (lim : PackLimit T F k) {P : Finset (Fin N) → Prop}
    (lift : ∀ S, P S → ∃ x, PositiveWord T F x ∧ On S x) : Limit P k := by
  intro n f hf pair
  choose g word sub using fun i ↦ lift _ (hf i)
  refine lim n g word (fun i ↦ ?_)
  by_cases h : ∃ j, i ∈ f j
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rcases (word j).2.1 i with z|z <;> omega
    exact fun l _ ne ↦ sub l i (fun hi ↦ disjoint_left.mp (pair ne) hi hj)
  simp only [not_exists] at h
  rw [sum_eq_zero (fun j _ ↦ sub j i (h j))]
  exact zero_le_one

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Potential differences on a connected comparison graph

The preorder may identify vertices. For a directed graph, use its
reachability preorder. Connectivity here means that every proper
nonempty upper set is crossed. Only the allowed occurrences are shown.
-/


/-!
# Bounding total weight by the range of the weighted height

Every strictly increasing integral potential increases by at least one
on some comparable pair of extremes. All comparable pairs contribute
nonnegatively, so their total weighted increase bounds the packing.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

theorem heightPacking_of_range (range : (
    open Matrix Gain in
    ∀ {V E : Type} [Preorder V] (occ : E → Finset V) (k : ℕ) (L : ℝ),
      0 ≤ L → CutLimit occ k → ∀ H : V → ℝ, Monotone H →
      (∀ e, ∀ x ∈ occ e, ∀ y ∈ occ e, H y - H x ≤ L) →
      ∀ x y, H y - H x ≤ ((k : ℝ) + 1) * (L + 1))) :
    open Matrix Gain in
    ∀ {V E : Type} [Preorder V] (occ : E → Finset V) (k : ℕ) (L : ℝ),
      0 ≤ L → CutLimit occ k → Extremes V k →
      ∀ {ι : Type} [Fintype ι] (g : ι → V → ℤ) (w : ι → ℝ),
        (∀ i, Increases (g i)) → (∀ i, 0 ≤ w i) →
        (∀ e, ∀ x ∈ occ e, ∀ y ∈ occ e,
          ∑ i, w i * ((g i y : ℝ) - (g i x : ℝ)) ≤ L) →
        ∑ i, w i ≤ (k : ℝ)^2 * ((k : ℝ) + 1) * (L + 1) := by
  classical
  intro V E _ occ k L hL cuts extremes ι _ g w inc pos load
  obtain ⟨A, B, ha, hb, cover⟩ := extremes
  let P := (A ×ˢ B).filter (fun pair ↦ pair.1 ≤ pair.2)
  have size : (P.card : ℝ) ≤ (k : ℝ)^2 := by
    have bound : P.card ≤ k * k :=
      (card_filter_le ..).trans (by rw [card_product]; exact Nat.mul_le_mul ha hb)
    rw [sq]
    exact_mod_cast bound
  let H (x : V) := ∑ i, w i * (g i x : ℝ)
  have mono : Monotone H := by
    intro x y h
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by exact_mod_cast (inc i).1 h) (pos i)
  have diff (x y : V) : H y - H x = ∑ i, w i * ((g i y : ℝ) - (g i x : ℝ)) := by
    simp only [H, mul_sub, sum_sub_distrib]
  have bound := range occ k L hL cuts H mono
    (fun e x hx y hy ↦ (diff x y).trans_le (load e x hx y hy))
  let contribution (i : ι) (p : V × V) := w i * ((g i p.2 : ℝ) - (g i p.1 : ℝ))
  have charge (i : ι) : w i ≤ ∑ p ∈ P, contribution i p := by
    obtain ⟨mon, x, y, xy, lt⟩ := inc i
    obtain ⟨a, memA, ax⟩ := (cover x).1
    obtain ⟨b, memB, yb⟩ := (cover y).2
    have mem : (a, b) ∈ P :=
      mem_filter.mpr ⟨mem_product.mpr ⟨memA, memB⟩, ax.trans (xy.trans yb)⟩
    have strict := (mon ax).trans_lt (lt.trans_le (mon yb))
    have gap : (1 : ℝ) ≤ (g i b : ℝ) - (g i a : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ g i b - g i a by omega)
    refine (le_mul_of_one_le_right (pos i) gap).trans ?_
    apply single_le_sum (f := contribution i) _ mem
    intro p hp
    exact mul_nonneg (pos i) (sub_nonneg.mpr (by exact_mod_cast mon (mem_filter.mp hp).2))
  calc
    _ ≤ ∑ i, ∑ p ∈ P, contribution i p := sum_le_sum fun i _ ↦ charge i
    _ = ∑ p ∈ P, (H p.2 - H p.1) := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ ↦ (diff p.1 p.2).symm
    _ ≤ ∑ _p ∈ P, ((k : ℝ) + 1) * (L + 1) := sum_le_sum fun p _ ↦ bound p.1 p.2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc ((k : ℝ)^2)]
      exact mul_le_mul_of_nonneg_right size (by positivity)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Extreme classes of a finite comparison graph

The complements of the downsets of distinct minimal classes give
edge-disjoint cuts. The dual argument applies to maximal classes.
The slack of one also covers the case of a single class.
-/


/-!
# Packing upper cuts by their binary tensions

The potential equal to one on an upper set and zero elsewhere is monotone.
Its edge differences select exactly the allowed labels entering that set.
Connectivity ensures that a proper cut gives a nonzero word.
-/


/-!
# Bounding the range of a monotone height by a cut limit

Between two sufficiently separated heights, place `k + 1` thresholds
at spacing `L + 1`. Each defines a proper upper set. The oscillation
bound on an occurrence prevents it from crossing two thresholds.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

theorem heightRange :
    open Finset Matrix Gain in
    ∀ {V E : Type} [Preorder V] (occ : E → Finset V) (k : ℕ) (L : ℝ),
      0 ≤ L → CutLimit occ k → ∀ H : V → ℝ, Monotone H →
      (∀ e, ∀ x ∈ occ e, ∀ y ∈ occ e, H y - H x ≤ L) →
      ∀ x y, H y - H x ≤ ((k : ℝ) + 1) * (L + 1) := by
  intro V E _ occ k L hL limit H mono osc x y
  by_contra! gap
  let level (i : Fin (k + 1)) : ℝ := H x + ((i.val : ℝ) + 1) * (L + 1)
  let U (i : Fin (k + 1)) := {v | level i ≤ H v}
  have width : 0 < L + 1 := by positivity
  have cuts (i) : UpCut (U i) := by
    refine ⟨fun _ _ h hv ↦ le_trans hv (mono h), ⟨y, ?_⟩, ⟨x, ?_⟩⟩
    · have hi : (i.val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      change level i ≤ H y
      unfold level
      linarith [mul_le_mul_of_nonneg_right (add_le_add_left hi 1) width.le]
    · change ¬ level i ≤ H x
      exact not_le.mpr (lt_add_of_pos_right _ (by positivity))
  have order (e i j) (hi : Straddles (occ e) (U i)) (hj : Straddles (occ e) (U j)) :
      i ≤ j := by
    by_contra! lt
    obtain ⟨a, ha, high⟩ := hi.1
    obtain ⟨b, hb, low⟩ := hj.2
    change level i ≤ H a at high
    change ¬ level j ≤ H b at low
    have step : (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast (show j.val + 1 ≤ i.val from lt)
    unfold level at high low
    linarith [mul_le_mul_of_nonneg_right step width.le, osc e b hb a ha]
  exact (Nat.not_succ_le_self k) (limit _ U cuts fun e i j hi hj ↦
    le_antisymm (order e i j hi hj) (order e j i hj hi))

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Covering admissible supports by rare types

Take every allowed label whose type occurs at most `k` times. A support
avoiding these labels would admit `k + 1` disjoint replacements, using
one representative of each required type in each replacement.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

/-- Choose the representatives independently in each fiber. Indices of
different types cannot select the same label. -/
private theorem representatives {V : Type} [DecidableEq V] {c n : ℕ}
    (τ : V → Fin c) (F : Finset V) (A : Finset (Fin c))
    (enough : ∀ t ∈ A, n ≤ (F.filter fun v ↦ τ v = t).card) :
    ∃ f : Fin n → Finset V, (∀ i, f i ⊆ F ∧ A ⊆ (f i).image τ) ∧
      Pairwise (fun i j ↦ Disjoint (f i) (f j)) := by
  let fiber (t : A) := F.filter fun v ↦ τ v = t.val
  have emb (t : A) : Nonempty (Fin n ↪ ↥(fiber t)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact enough t t.property
  let pick (t : A) := Classical.choice (emb t)
  let label (i : Fin n) (t : A) := (pick t i).val
  have spec (i t) : label i t ∈ F ∧ τ (label i t) = t.val :=
    mem_filter.mp (pick t i).property
  refine ⟨fun i ↦ univ.image (label i), ?_, ?_⟩
  · intro i
    constructor
    · intro v hv
      obtain ⟨t, _, rfl⟩ := mem_image.mp hv
      exact (spec i t).1
    · intro t ht
      let a : A := ⟨t, ht⟩
      exact mem_image.mpr ⟨label i a, mem_image_of_mem _ (mem_univ a), (spec i a).2⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro v hi hj
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    obtain ⟨u, _, eq⟩ := mem_image.mp hj
    have same : u = t := Subtype.ext
      ((spec j u).2.symm.trans ((congrArg τ eq).trans (spec i t).2))
    subst u
    exact ne ((pick t).injective (Subtype.ext eq.symm))

theorem typeCover :
    open Gain in
    ∀ {V : Type} [Fintype V] [DecidableEq V] {c k : ℕ} (τ : V → Fin c)
      (F : Finset V) (P : Finset V → Prop), Limit P k →
      (∀ S, P S → S ⊆ F) →
      (∀ S, P S → ∀ R ⊆ F, S.image τ ⊆ R.image τ → P R) →
        ∃ Z ⊆ F, Z.card ≤ c * k ∧ ∀ S, P S → (Z ∩ S).Nonempty := by
  intro V _ _ c k τ F P lim allowed replace
  let fiber (t : Fin c) := F.filter fun v ↦ τ v = t
  let rare := univ.filter fun t ↦ (fiber t).card ≤ k
  refine ⟨rare.biUnion fiber, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp ht).1
  · have bound : rare.card ≤ c := by simpa using card_le_univ rare
    exact (card_biUnion_le_card_mul rare fiber k (fun _ ht ↦ (mem_filter.mp ht).2)).trans
      (Nat.mul_le_mul_right k bound)
  · intro S hs
    by_contra miss
    have enough (t) (ht : t ∈ S.image τ) : k + 1 ≤ (fiber t).card := by
      apply Nat.lt_of_not_ge
      intro small
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
      apply miss
      refine ⟨v, mem_inter.mpr ⟨mem_biUnion.mpr ⟨τ v, ?_, ?_⟩, hv⟩⟩
      · exact mem_filter.mpr ⟨mem_univ _, small⟩
      · exact mem_filter.mpr ⟨allowed S hs hv, rfl⟩
    obtain ⟨f, spec, pair⟩ := representatives τ F (S.image τ) enough
    exact Nat.not_succ_le_self k (lim _ f
      (fun i ↦ replace S hs _ (spec i).1 (spec i).2) pair)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Bounding the mass of overlapping regions

Each index contributes to at least one member of the cover. Repeated
contributions can only increase the sum for nonnegative weights.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset
open scoped Classical

/-- A uniform bound on the weight covered by one member gives a
total bound proportional to the number of members. -/
theorem mass_of_cover {ι V : Type} [Fintype ι] [DecidableEq V] {w : ι → ℝ}
    (nn : ∀ i, 0 ≤ w i) (C : Finset V) (P : V → ι → Prop)
    (hit : ∀ i, ∃ v ∈ C, P v i) {B : ℝ}
    (bound : ∀ v ∈ C, ∑ i ∈ univ.filter (fun i ↦ P v i), w i ≤ B) :
    ∑ i, w i ≤ C.card * B := by
  calc
    _ ≤ ∑ v ∈ C, ∑ i ∈ univ.filter (fun i ↦ P v i), w i := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      obtain ⟨v, hv, hvi⟩ := hit i
      have pos (a) (_ : a ∈ C) : 0 ≤ if P a i then w i else 0 := by
        split
        · exact nn i
        · exact le_rfl
      exact (ite_eq_left hvi : (if P v i then w i else 0) = w i).symm.trans_le
        (single_le_sum pos hv)
    _ ≤ ∑ _v ∈ C, B := sum_le_sum bound
    _ = C.card * B := by simp

/-- Counting the indices satisfying both predicates twice is an upper bound. -/
theorem mass_union {ι : Type} [Fintype ι] {w : ι → ℝ}
    (nn : ∀ i, 0 ≤ w i) (P Q : ι → Prop) :
    (∑ i ∈ univ.filter (fun i ↦ P i ∨ Q i), w i) ≤
      (∑ i ∈ univ.filter P, w i) + ∑ i ∈ univ.filter Q, w i := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp, hq, nn i]

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Fractional packing for potential differences -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Gain

theorem heightPacking :
    open Matrix in
    ∀ {V E : Type} [Preorder V] (occ : E → Finset V) (k : ℕ) (L : ℝ),
      0 ≤ L → CutLimit occ k → Extremes V k →
      ∀ {ι : Type} [Fintype ι] (g : ι → V → ℤ) (w : ι → ℝ),
        (∀ i, Increases (g i)) → (∀ i, 0 ≤ w i) →
        (∀ e, ∀ x ∈ occ e, ∀ y ∈ occ e,
          ∑ i, w i * ((g i y : ℝ) - (g i x : ℝ)) ≤ L) →
        ∑ i, w i ≤ (k : ℝ)^2 * ((k : ℝ) + 1) * (L + 1) := heightPacking_of_range heightRange


end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # The weight of a packing is bounded by the size of a transversal -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain

theorem Load.hit {V ι : Type} [Fintype ι] [DecidableEq V] {f : ι → Finset V}
    {w : ι → ℝ} {u : ℝ} (load : Load f w u) (nn : ∀ i, 0 ≤ w i)
    (X : Finset V) (hits : ∀ i, (X ∩ f i).Nonempty) :
    (∑ i, w i) ≤ X.card * u := by
  have empty : univ.filter (fun i ↦ Disjoint (f i) X) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (hits i).ne_empty (disjoint_iff_inter_eq_empty.mp (mem_filter.mp hi).2.symm)
  simpa [empty] using load.deletion nn X

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Restricting a packing to selected circuits or charging a set of traces -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {w : ι → ℝ}
  {g : ι → Fin n → ℝ} {L B : ℝ}

theorem LimitedLoad.restrict {P : (Fin n → ℝ) → Prop} (bound : LimitedLoad P L B)
    (nn : ∀ i, 0 ≤ w i) (unit : ∀ i j, g i j = 0 ∨ |g i j| = 1)
    (load : ∀ j, (∑ i, if g i j = 0 then 0 else w i) ≤ L)
    (A : Finset ι) (good : ∀ i ∈ A, P (g i)) : ∑ i ∈ A, w i ≤ B := by
  rw [← sum_coe_sort]
  refine bound (fun i : A ↦ g i) (fun i ↦ w i) (fun i ↦ good i i.property)
    (fun i ↦ nn i) (fun i ↦ unit i) (fun j ↦ ?_)
  let cost (i) := if g i j = 0 then 0 else w i
  rw [show (∑ i : A, if g i.val j = 0 then 0 else w i.val) = ∑ i ∈ A, cost i from
    sum_coe_sort A cost]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ A) ?_) (load j)
  intro i _ _
  unfold cost
  split
  · exact le_rfl
  exact nn i

theorem trace_charge (nn : ∀ i, 0 ≤ w i)
    (load : ∀ j, (∑ i, if g i j = 0 then 0 else w i) ≤ L)
    (Z : Finset (Fin n)) (A : Finset ι)
    (hit : ∀ i ∈ A, ∃ j ∈ Z, g i j ≠ 0) : ∑ i ∈ A, w i ≤ Z.card * L := by
  let cost j i := if g i j = 0 then 0 else w i
  have pos (j i) : 0 ≤ cost j i := by unfold cost; split <;> simp [nn i]
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ Z, cost j i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,ne⟩ := hit i hi
      have eq : cost j i = w i := by simp [cost,ne]
      exact eq.symm.trans_le (single_le_sum (fun a _ ↦ pos a i) hj)
    _ ≤ ∑ _j ∈ Z, L := by
      rw [sum_comm]
      exact sum_le_sum fun j _ ↦ le_trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ ↦ pos j i)) (load j)
    _ = _ := by simp

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Packing from a graph display

The load at any one graph vertex is bounded by the load at its tag.
The tags may repeat, since the directed packing theorem checks the
capacity separately at each vertex.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

theorem graphDisplayBound (k : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} (P : (Fin n → ℝ) → Prop),
      GraphDisplay k P → LimitedLoad P (2 * ((k : ℝ) + 1)) B := by
  obtain ⟨b, _, bound⟩ := directedPacking k
  refine ⟨b * 2 * (k + 1), ?_⟩
  intro n P display ι _ g w good pos _ load
  obtain ⟨a, D, tag, lim, show_live⟩ := display
  choose f live active using fun i ↦ show_live _ (good i)
  let L := 2 * ((k : ℝ) + 1)
  have hL : 0 < L := by unfold L; positivity
  have cap : Load f (fun i ↦ w i / L) 1 := by
    intro v
    have h : (∑ i, if v ∈ f i then w i else 0) ≤ L := by
      refine (sum_le_sum fun i _ ↦ ?_).trans (load (tag v))
      by_cases hi : v ∈ f i
      · simp [hi, active i v hi]
      simp only [ite_eq_right hi]
      split
      · exact le_rfl
      · exact pos i
    simpa only [sum_div, ite_div, zero_div] using (div_le_one hL).mpr h
  have total := bound D lim f (fun i ↦ w i / L) live (fun i ↦ div_nonneg (pos i) hL.le) cap
  rw [← sum_div, div_le_iff₀ hL] at total
  simpa [L, mul_assoc] using total

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Packing through an ordered display

For each ordered pair in an occurrence, the tagged coordinate bounds
the potential difference. Its active weight therefore bounds the total
weighted increase on that pair, as required by height packing.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

/-- The mass bound depends only on the common cut and extremal bounds
and the load allowed on each tagged coordinate. -/
theorem orderDisplayBound (k : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} (P : (Fin n → ℝ) → Prop),
      OrderDisplay k P → LimitedLoad P (2 * ((k : ℝ) + 1)) B := by
  let B := (k + 1)^2 * ((k + 1) + 1) * (2 * (k + 1) + 1)
  refine ⟨B, ?_⟩
  intro n P display ι _ f w words nn unit load
  obtain ⟨a, b, ord, occ, tag, cuts, ext, read⟩ := display
  choose g inc diff using fun i ↦ read (f i) (words i)
  have cap (e : Fin b) (x : Fin a) (hx : x ∈ occ e) (y : Fin a) (hy : y ∈ occ e) :
      ∑ i, w i * ((g i y : ℝ) - (g i x : ℝ)) ≤ 2 * ((k : ℝ) + 1) := by
    refine le_trans (sum_le_sum fun i _ ↦ ?_) (load (tag e x y))
    have le := mul_le_mul_of_nonneg_left (diff i e x hx y hy) (nn i)
    by_cases zero : f i (tag e x y) = 0
    · simpa [zero] using le
    · simpa [zero, (unit i (tag e x y)).resolve_left zero] using le
  have total := @heightPacking (Fin a) (Fin b) ord occ (k + 1) (2 * ((k : ℝ) + 1))
    (by positivity) cuts ext ι _ g w inc nn cap
  simpa only [B, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    using total

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Fractional load of a display with at most 243 oriented types

Select one admissible support for each vector. Each displayed label
inherits the load bound of its tagged coordinate, even if several labels
share a tag. The rare types cover the supports with at most `243 * k` labels.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

theorem typeDisplayBound (k : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} (P : (Fin n → ℝ) → Prop),
      TypeDisplay k P → LimitedLoad P (2 * ((k : ℝ) + 1)) B := by
  classical
  refine ⟨243 * k * (2 * (k + 1)), ?_⟩
  rintro n P ⟨a, τ, Q, tag, lim, replace, read⟩ ι _ g w hp nn _ cap
  obtain ⟨Z, _, small, hits⟩ := typeCover τ univ Q lim (fun _ _ ↦ subset_univ _)
    (fun S hs R _ ↦ replace S hs R)
  choose f valid charged using fun i ↦ read (g i) (hp i)
  have load : Load f w (2 * ((k : ℝ) + 1)) := by
    intro j
    refine le_trans (sum_le_sum ?_) (cap (tag j))
    intro i _
    by_cases h : j ∈ f i
    · simp [h, charged i j h]
    · rw [ite_eq_right h]
      exact ite_nonneg le_rfl (nn i)
  refine (load.hit nn Z (fun i ↦ hits _ (valid i))).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul 2, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (by positivity)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# A crossing circuit uses a boundary coordinate

If every boundary coordinate vanished, separation would put the restriction
to the region in the kernel. A crossing makes that restriction nonzero
with strictly smaller support, contradicting circuit minimality.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Finset Gain

theorem active_eq {N n : ℕ} {π : Fin N → Fin n} {x : Fin N → ℤ} {y : Fin n → ℝ}
    (proj : y ∘ π = realGain x) : active π y = used x := by
  ext i
  have hi : y (π i) = (x i : ℝ) := congrFun proj i
  simp [active, used, hi]

theorem crossWitness :
    open scoped Classical in
    ∀ {N h n e : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
      (π : Fin N → Fin n) (F B : Finset (Fin N)) (J : Finset (Fin n)),
      Separated T E π B J → ∀ (x : Fin N → ℤ) (y : Fin n → ℝ),
        PositiveCircuit T F x → realMatrix E *ᵥ y = 0 → y ∘ π = realGain x →
        Crosses (active π y) B → ∃ j ∈ J, y j ≠ 0 := by
  intro N h n e T E π F B J sep x y hx hy proj cross
  rw [active_eq proj] at cross
  by_contra! vanish
  let z : Fin N → ℝ := fun i ↦ if i ∈ B then y (π i) else 0
  have coord (i) : y (π i) = (x i : ℝ) := congrFun proj i
  have pos (i) : 0 ≤ z i := by
    apply ite_nonneg _ le_rfl
    rcases hx.1.2.1 i with h | h <;> simp [coord, h]
  have nz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := cross.1
    obtain ⟨used_i, inside⟩ := mem_inter.mp hi
    intro eq
    exact (mem_filter.mp used_i).2 (by simpa [z, inside, coord] using congrFun eq i)
  have sub (i) (hi : x i = 0) : z i = 0 := by simp [z, coord, hi]
  have back := hx.2 z pos nz (sep y hy vanish) sub
  apply cross.2
  intro i hi
  by_contra outside
  exact (mem_filter.mp hi).2 (back i (by simp [z, outside]))

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # A common packing estimate for the three local displays -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset
open scoped Classical

theorem LimitedLoad.increase {n : ℕ} {P : (Fin n → ℝ) → Prop} {L A B : ℝ}
    (h : LimitedLoad P L A) (le : A ≤ B) : LimitedLoad P L B :=
  fun g w p nn unit load ↦ (h g w p nn unit load).trans le

theorem displayPacking :
    open Gain Matrix in
    ∀ k : ℕ, ∃ b : ℕ, ∀ {n : ℕ} (P : (Fin n → ℝ) → Prop),
      LocalDisplay k P → LimitedLoad P (2 * ((k : ℝ) + 1)) b := by
  intro k
  obtain ⟨a,graph⟩ := graphDisplayBound k
  obtain ⟨b,types⟩ := typeDisplayBound k
  obtain ⟨c,order⟩ := orderDisplayBound k
  let B := a+b+c
  let L := 2 * (k+1)
  refine ⟨B + 3*k*L,?_⟩
  rintro n P ⟨Z,size,kind⟩
  let Q := fun y ↦ P y ∧ ∀ j ∈ Z, y j = 0
  have est : LimitedLoad Q (2 * ((k : ℝ) + 1)) (B : ℝ) := by
    rcases kind with h|h|h
    · exact LimitedLoad.increase (P := Q) (graph Q h) (Nat.cast_le.mpr (by unfold B; omega))
    · exact LimitedLoad.increase (P := Q) (types Q h) (Nat.cast_le.mpr (by unfold B; omega))
    exact LimitedLoad.increase (P := Q) (order Q h) (Nat.cast_le.mpr (by unfold B; omega))
  intro ι _ g w good nn unit load
  let clean := fun i ↦ ∀ j ∈ Z, g i j = 0
  have kept := est.restrict nn unit load (univ.filter clean)
    (fun i hi ↦ ⟨good i,(mem_filter.mp hi).2⟩)
  have drop := trace_charge nn load Z (univ.filter (fun i ↦ ¬ clean i)) (by
    intro i hi
    have h := (mem_filter.mp hi).2
    unfold clean at h
    push Not at h
    exact h)
  have eq : 2 * ((k : ℝ) + 1) = (L : ℝ) := by simp [L]
  rw [eq] at drop
  rw [← sum_filter_add_sum_filter_not univ clean, Nat.cast_add,Nat.cast_mul]
  exact add_le_add kept (drop.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)))

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Covering a family by its smallest occupied regions

Select a smallest region containing a remaining support. Every support
meeting it is central there or crosses it. A support inside the region
can be added to any packing disjoint from the region, so recursion
on those disjoint supports costs one less.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

private theorem cover_family {V : Type} [DecidableEq V] [Fintype V]
    {k : ℕ} (R : Finset (Finset V)) (root : univ ∈ R) (P : Finset V → Prop)
    (lim : Limit P k) :
    ∃ C ⊆ R, C.card ≤ k ∧ ∀ S, P S → ∃ B ∈ C, Crosses S B ∨ Central R B S := by
  classical
  induction k generalizing P with
  | zero =>
    refine ⟨∅, empty_subset _, le_rfl, fun S hs ↦ ?_⟩
    have := lim 1 (fun _ ↦ S) (fun _ ↦ hs)
      (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim)
    omega
  | succ k ih =>
    by_cases ex : ∃ S, P S
    · obtain ⟨S, hS⟩ := ex
      let occupied := R.filter (fun B ↦ ∃ A, P A ∧ A ⊆ B)
      obtain ⟨B, hB, best⟩ := occupied.exists_min_image Finset.card
        ⟨univ, mem_filter.mpr ⟨root, S, hS, subset_univ _⟩⟩
      obtain ⟨br, A, ha, ab⟩ := mem_filter.mp hB
      have smaller : Limit (fun T ↦ P T ∧ Disjoint B T) k := by
        intro n f hf pw
        exact lim.beside ha n f (fun i ↦ ⟨(hf i).1, (hf i).2.mono_left ab⟩) pw
      obtain ⟨C, sub, size, cover⟩ := ih _ smaller
      refine ⟨insert B C, insert_subset br sub,
        (card_insert_le B C).trans (Nat.succ_le_succ size), fun T ht ↦ ?_⟩
      by_cases away : Disjoint B T
      · obtain ⟨D, hd, good⟩ := cover T ⟨ht, away⟩
        exact ⟨D, mem_insert_of_mem hd, good⟩
      refine ⟨B, mem_insert_self .., ?_⟩
      by_cases tb : T ⊆ B
      · refine Or.inr ⟨tb, fun D hd proper td ↦ ?_⟩
        exact (card_lt_card proper).not_ge (best D (mem_filter.mpr ⟨hd, T, ht, td⟩))
      · obtain ⟨v, vb, vt⟩ := not_disjoint_iff.mp away
        exact Or.inl ⟨⟨v, mem_inter.mpr ⟨vt, vb⟩⟩, tb⟩
    · exact ⟨∅, empty_subset _, Nat.zero_le _, fun S hs ↦ (ex ⟨S, hs⟩).elim⟩

theorem regionCover :
    open Matrix Gain in
    open scoped Classical in
    ∀ {V ι : Type} [DecidableEq V] [Fintype V] [Fintype ι] {k : ℕ}
      (R : Finset (Finset V)) (f : ι → Finset V), univ ∈ R →
      (∀ i, (f i).Nonempty) → Limit (fun S ↦ ∃ i, f i = S) k →
      ∃ C ⊆ R, C.card ≤ k ∧ ∀ i, ∃ B ∈ C, Crosses (f i) B ∨ Central R B (f i) := by
  intro V ι _ _ _ k R f root _ lim
  obtain ⟨C, sub, size, cover⟩ := cover_family R root _ lim
  exact ⟨C, sub, size, fun i ↦ cover (f i) ⟨i, rfl⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Hitting a family of bounded sets with a packing limit

Reserve one member and recurse on sets disjoint from it. The reserved
member hits every set excluded from the recursion. Even an empty
member would consume one unit of the packing limit, since repetitions
are allowed whenever disjoint.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MarkedTypes

open Finset

variable {V : Type} [DecidableEq V] {b m : ℕ}

theorem cover {P : Finset V → Prop} (size : ∀ S, P S → S.card ≤ b)
    (lim : Limit P m) :
    ∃ C : Finset V, C.card ≤ m * b ∧ ∀ S, P S → ∃ v ∈ C, v ∈ S := by
  induction m generalizing P with
  | zero =>
    refine ⟨∅, by simp, fun S hS ↦ ?_⟩
    have le := lim 1 (fun _ ↦ S) (fun _ ↦ hS) (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim)
    omega
  | succ m ih =>
    by_cases some : ∃ S, P S
    · obtain ⟨S, hS⟩ := some
      obtain ⟨C, small, hit⟩ := ih (fun A h ↦ size A h.1) (lim.beside hS)
      refine ⟨C ∪ S, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add small (size S hS))
      intro A hA
      by_cases disj : Disjoint S A
      · obtain ⟨v, hv, ha⟩ := hit A ⟨hA, disj⟩
        exact ⟨v, mem_union_left _ hv, ha⟩
      obtain ⟨v, hv, ha⟩ := not_disjoint_iff.mp disj
      exact ⟨v, mem_union_right _ hv, ha⟩
    exact ⟨∅, by simp, fun S hS ↦ (some ⟨S, hS⟩).elim⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.MarkedTypes

/-! # A short disjoint subfamily of label zero

With as many items as group elements the prefix sums, including the
empty sum, have a repetition. The intervening items are a nonempty
family to which the short-family hypothesis applies.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.MarkedTypes

open Finset

variable {G I V : Type} [AddCommGroup G] [Fintype G]

private theorem zero_block (g : Fin (Fintype.card G) → G) :
    ∃ S : Finset (Fin (Fintype.card G)), S.Nonempty ∧ ∑ i ∈ S, g i = 0 := by
  let pref (j : Fin (Fintype.card G + 1)) := univ.filter (fun i : Fin (Fintype.card G) ↦
    i.val < j.val)
  let total (j) := ∑ i ∈ pref j, g i
  obtain ⟨p, q, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt total
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨s, t, lt, same⟩ : ∃ s t, s < t ∧ total s = total t := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨p, q, h, eq⟩
    exact ⟨q, p, h, eq.symm⟩
  have sub : pref s ⊆ pref t := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hi).2 lt⟩
  refine ⟨pref t \ pref s, ?_, ?_⟩
  · have hs : s.val < Fintype.card G := lt_of_lt_of_le lt (Nat.le_of_lt_succ t.isLt)
    exact ⟨⟨s.val, hs⟩, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, lt⟩,
      fun h ↦ (lt_irrefl s.val) (mem_filter.mp h).2⟩⟩
  rw [sum_sdiff_eq_sub sub, sub_eq_zero]
  exact same.symm

/-- In a disjoint family of group order many items, some nonempty
subfamily has value zero. No injectivity of the item list is needed. -/
theorem value_zero (g : I → G) (c : I → ℤ) (L : I → Finset V)
    (test : ∀ m : ℕ, m ≤ Fintype.card G → ∀ f : Fin m → I,
      Pairwise (fun i j ↦ Disjoint (L (f i)) (L (f j))) →
      (∑ i, g (f i)) = 0 → (∑ i, c (f i)) = 0)
    (f : Fin (Fintype.card G) → I)
    (pw : Pairwise fun i j ↦ Disjoint (L (f i)) (L (f j))) :
    ∃ S : Finset (Fin (Fintype.card G)), S.Nonempty ∧ ∑ i ∈ S, c (f i) = 0 := by
  obtain ⟨S, ne, zero⟩ := zero_block (g ∘ f)
  let e := S.orderIsoOfFin rfl
  have reindex {A : Type} [AddCommMonoid A] (a : I → A) :
      ∑ i, a (f (e i).val) = ∑ j ∈ S, a (f j) := by
    rw [← sum_attach S (fun j ↦ a (f j))]
    exact Fintype.sum_equiv e.toEquiv (fun i ↦ a (f (e i).val))
      (fun j ↦ a (f j.val)) fun i ↦ rfl
  refine ⟨S, ne, ?_⟩
  rw [← reindex c]
  apply test S.card (by simpa using card_le_univ S) (fun i ↦ f (e i).val)
  · exact fun _ _ h ↦ pw fun he ↦ h (e.injective (Subtype.ext he))
  rw [reindex g]
  exact zero

end GroupOptimization.DeltaModularIP.Shared.Packing.MarkedTypes

/-! # A mass bound linear in the group order

Split by the sign of the value. No disjoint family of either sign can
reach the group order, since a short subfamily of label zero would
still have strictly signed value. Hit the two classes separately and
charge every weight to a vertex in the union of the hitting sets.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset MarkedTypes

/-- If every short disjoint family of label zero has value zero,
bounded load on individual support vertices bounds the total mass. -/
theorem markedTypes :
    ∀ {I V G : Type} [Fintype I] [DecidableEq V] [AddCommGroup G] [Fintype G]
      (g : I → G) (c : I → ℤ) (L : I → Finset V) (b : ℕ) (w : I → ℝ) (D : ℝ),
      (∀ i, c i ≠ 0) → (∀ i, (L i).card ≤ b) → (∀ i, 0 ≤ w i) → 0 ≤ D →
      (∀ v, (∑ i, if v ∈ L i then w i else 0) ≤ D) →
      (∀ m : ℕ, m ≤ Fintype.card G → ∀ f : Fin m → I,
        Pairwise (fun i j ↦ Disjoint (L (f i)) (L (f j))) →
        (∑ i, g (f i)) = 0 → (∑ i, c (f i)) = 0) →
      (∑ i, w i) ≤ 2 * (Fintype.card G : ℝ) * (b : ℝ) * D := by
  intro I V G _ _ _ _ g c L b w D nz size nn hD load test
  let family (p : I → Prop) (S : Finset V) := ∃ i, p i ∧ L i = S
  have small (p) (S) (hs : family p S) : S.card ≤ b := by
    obtain ⟨i, _, rfl⟩ := hs
    exact size i
  have lim (p : I → Prop)
      (sign : (∀ i, p i → 0 < c i) ∨ (∀ i, p i → c i < 0)) :
      Limit (family p) (Fintype.card G) := by
    intro m S hs pw
    choose f good eq using hs
    by_contra! many
    let e := Fin.castLE many.le
    have disj : Pairwise fun i j ↦ Disjoint (L (f (e i))) (L (f (e j))) := by
      intro i j ne
      rw [eq, eq]
      exact pw fun h ↦ ne (Fin.ext (congrArg (fun t : Fin m ↦ t.val) h))
    obtain ⟨s, ne, zero⟩ := value_zero g c L test (f ∘ e) disj
    rcases sign with pos|neg
    · exact (sum_pos (fun i _ ↦ pos _ (good (e i))) ne).ne' zero
    exact (sum_neg (fun i _ ↦ neg _ (good (e i))) ne).ne zero
  let pos := fun i ↦ 0 < c i
  let neg := fun i ↦ c i < 0
  obtain ⟨A, ha, hitA⟩ := cover (small pos) (lim pos (.inl fun _ h ↦ h))
  obtain ⟨B, hb, hitB⟩ := cover (small neg) (lim neg (.inr fun _ h ↦ h))
  have hit (i) : ∃ v ∈ A ∪ B, v ∈ L i := by
    rcases lt_or_gt_of_ne (nz i) with h|h
    · obtain ⟨v, hv, hi⟩ := hitB _ ⟨i, h, rfl⟩
      exact ⟨v, mem_union_right _ hv, hi⟩
    obtain ⟨v, hv, hi⟩ := hitA _ ⟨i, h, rfl⟩
    exact ⟨v, mem_union_left _ hv, hi⟩
  have count : (A ∪ B).card ≤ 2 * Fintype.card G * b := by
    rw [mul_assoc, two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add ha hb)
  refine (mass_of_cover nn (A ∪ B) (fun v i ↦ v ∈ L i) hit (B := D) ?_).trans ?_
  · intro v _
    rw [sum_filter]
    refine (sum_le_sum fun i _ ↦ ?_).trans (load v)
    by_cases h : v ∈ L i <;> simp [h]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) hD

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# A TU extension with identifiable coordinates from the signed tree

The earlier signed tree distinguishes original and virtual coordinates.
Projection onto the original coordinates need not be injective in the
abstract interface. We can pin redundant coordinates at zero, retaining
all projections and total unimodularity.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Gain Matrix GroupConstrainedIP

variable {N h b k n e : ℕ}

structure SignedModel (T : Matrix (Fin h) (Fin N) ℤ) (S : SignedTree N b k) : Prop where
  valid : S.Valid
  integer : ∀ x : Fin N → ℤ, T *ᵥ x = 0 ↔ S.Matched x
  real : ∀ x : Fin N → ℝ, realMatrix T *ᵥ x = 0 ↔ S.Matched x

/-- The trace coordinates and the zero constraints on them are retained
in their original names. -/
structure TreeExtension (T : Matrix (Fin h) (Fin N) ℤ) (S : SignedTree N b k)
    (E : Matrix (Fin e) (Fin n) ℤ) (ρ : Coordinates N k ≃ Fin n)
    (J : Finset (Coordinates N k)) : Prop where
  coupled : Coupled T E (ρ ∘ Sum.inl)
  auxiliary : ∀ i : Fin N, Sum.inl i ∉ J
  int : ∀ x : Fin n → ℤ, E *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ) ∧ ∀ i ∈ J, x (ρ i) = 0
  real : ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ↔ Joint S univ (x ∘ ρ) ∧ ∀ i ∈ J, x (ρ i) = 0

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Packing at one node of the signed decomposition

For each incident edge the wing consists of the nodes on the other
side from the current node. A support is visible at a node when it
is not contained in any one of those wings.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix GroupConstrainedIP Gain Assembly

variable {N h b k n e : ℕ} (S : SignedTree N b k)

def Owns (home : Fin N → Fin b) : Prop :=
  ∀ i u, (S.pos u i).isSome ↔ home i = u

def wing (u : Fin b) (j : Fin k) : Finset (Fin b) :=
  if S.tree.child j = u then (S.tree.branch j)ᶜ else S.tree.branch j

def below (home : Fin N → Fin b) (u : Fin b) : Finset (Fin N) :=
  univ.filter fun i ↦ home i ∈ S.tree.down u

def regions (home : Fin N → Fin b) : Finset (Finset (Fin N)) :=
  univ.image (below S home)

def Visible (home : Fin N → Fin b) (u : Fin b) (A : Finset (Fin N)) : Prop :=
  A.Nonempty ∧ ∀ j, S.incident u j → ∃ i ∈ A, home i ∉ wing S u j

def AtBag (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (ρ : Coordinates N k ≃ Fin n) (home : Fin N → Fin b)
    (F : Finset (Fin N)) (u : Fin b) (y : Fin n → ℝ) : Prop :=
  realMatrix E *ᵥ y = 0 ∧ Visible S home u (active (ρ ∘ Sum.inl) y) ∧
    ∃ x, PositiveCircuit T F x ∧ y ∘ (ρ ∘ Sum.inl) = realGain x

def BagDisplays : Prop :=
  ∀ {N h b k n e K : ℕ} (S : SignedTree N b k) (T : Matrix (Fin h) (Fin N) ℤ)
    (E : Matrix (Fin e) (Fin n) ℤ) (ρ : Coordinates N k ≃ Fin n)
    (J : Finset (Coordinates N k)) (home : Fin N → Fin b) (F : Finset (Fin N)),
    T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row → PackLimit T F K →
    SignedModel T S → TreeExtension T S E ρ J → Owns S home →
    ∀ u : Fin b, LocalDisplay K (AtBag S T E ρ home F u)

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Support restrictions on a local display -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix GroupConstrainedIP Finset Gain

variable {N h b k n K : ℕ}

theorem LocalDisplay.mono {P Q : (Fin n → ℝ) → Prop}
    (d : LocalDisplay K P) (le : ∀ y, Q y → P y) : LocalDisplay K Q := by
  obtain ⟨Z,hZ,d⟩ := d
  refine ⟨Z,hZ,?_⟩
  rcases d with graph | types | order
  · obtain ⟨a,D,tag,lim,give⟩ := graph
    exact Or.inl ⟨a,D,tag,lim,fun y hy ↦ give y ⟨le _ hy.1,hy.2⟩⟩
  · obtain ⟨a,τ,R,tag,lim,move,give⟩ := types
    exact Or.inr (Or.inl ⟨a,τ,R,tag,lim,move,fun y hy ↦ give y ⟨le _ hy.1,hy.2⟩⟩)
  obtain ⟨a,b,ord,occ,tag,lim,ends,give⟩ := order
  exact Or.inr (Or.inr ⟨a,b,ord,occ,tag,lim,ends,fun y hy ↦ give y ⟨le _ hy.1,hy.2⟩⟩)

theorem void_display {P : (Fin n → ℝ) → Prop} (void : ∀ y, ¬ P y) :
    LocalDisplay K P := by
  refine ⟨∅,by simp,Or.inl ⟨0,⊥,Fin.elim0,?_,fun y hy ↦ (void y hy.1).elim⟩⟩
  intro m f live _
  by_cases h : m = 0
  · omega
  obtain ⟨i,_⟩ := (live ⟨0,by omega⟩).1
  exact Fin.elim0 i

theorem exists_home {S : SignedTree N b k} (hs : S.Valid) : ∃ home, Owns S home := by
  have ex (i) : ∃ u, (S.pos u i).isSome ∧ ∀ v, (S.pos v i).isSome → v = u := hs.owns i
  choose home present unique using ex
  exact ⟨home,fun i u ↦ ⟨fun hu ↦ (unique i u hu).symm,fun he ↦ he ▸ present i⟩⟩

theorem no_columns (T : Matrix (Fin h) (Fin 0) ℤ) (F : Finset (Fin 0))
    (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row) :
    ∃ (n e : ℕ) (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin 0 → Fin n)
      (R : Finset (Finset (Fin 0))), Coupled T E π ∧ univ ∈ R ∧
      ∀ B ∈ R, (∃ J, J.card ≤ 3 ∧ Separated T E π B J) ∧
        LocalDisplay K (LocalCircuit T E π F R B) := by
  refine ⟨0,h,T,id,{univ},⟨tu,full,Function.injective_id,fun _ hx ↦ hx,
    fun y hy ↦ ⟨y,hy,rfl⟩,fun _ _ hx ↦ hx⟩,mem_singleton_self _,?_⟩
  intro B _
  refine ⟨⟨∅,by simp,?_⟩,void_display ?_⟩
  · intro y hy _
    convert hy using 2
  rintro _ ⟨_,_,x,hx,_⟩
  exact hx.1.2.2.2 (Subsingleton.elim _ _)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Local transfer data for a bag of a signed tree

A port is one original coordinate or one incident side. We use the
three entries of the trace in Paper II, padding a singleton by its
negative and zero. A reversible transfer can be realized with zero
original coordinates on a side without a positive circuit.

The packing condition permits arbitrary reversible corrections to the
sum of the transfers. This lets the graphic and matrix arguments use
an auxiliary transfer any number of times if it costs no original label.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Assembly StarRefinement Signed

abbrev Transfer := Fin 3 → ℤ

def Tiny (t : Transfer) : Prop := ∀ j, |t j| ≤ 1

structure Ports (I : Type) (a n : ℕ) where
  slot : I → Slot a
  tag : I → Fin 3 → Fin n
  allow : I → Transfer → Prop

namespace Ports

variable {I : Type} {a n : ℕ} (D : Ports I a n) (d : Display a)

def read (x : Fin a → ℤ) (i : I) : Transfer := (D.slot i).trace x

def Free (i : I) (t : Transfer) : Prop := D.allow i t ∧ D.allow i (-t)

def Paid (i : I) (t : Transfer) : Prop := D.allow i t ∧ ¬ D.allow i (-t)

def Feasible (x : Fin a → ℤ) : Prop :=
  Kernel d x ∧ (∀ i, D.allow i (D.read x i)) ∧ ∃ i, D.read x i ≠ 0

def Shape : Prop := match d with
  | .graphic _ G => G.Loopless ∧ ∀ i f, D.slot i = .triple f → Ordered G f
  | .cographic _ G => G.Connected ∧ G.Loopless ∧
      ∀ i f, D.slot i = .triple f → Inward G (Set.range f)
  | .matrix _ A => A.IsTotallyUnimodular ∧ (overQ A).rank ≤ 5 ∧ ∀ i, (D.slot i).short

structure Valid (K : ℕ) (P : (Fin n → ℝ) → Prop) : Prop where
  shape : D.Shape d
  distinct : ∀ i, (D.slot i).distinct
  apart : ∀ i j, i ≠ j → Disjoint (D.slot i).uses (D.slot j).uses
  cover : ∀ l : Fin a, ∃ i, l ∈ (D.slot i).uses
  zero : ∀ i, D.allow i 0
  add : ∀ i s t, D.allow i s → D.allow i t → D.allow i (s+t)
  realizes : ∀ i t, D.allow i t → ∃ z, D.read z i = t
  visible : ∀ y, P y → ∃ z, D.Feasible d z ∧ (∀ i, Tiny (D.read z i)) ∧
    ∀ i j, D.read z i j ≠ 0 → |y (D.tag i j)| = 1
  nontrivial : ∀ z, D.Feasible d z → ∃ i, D.Paid i (D.read z i)
  limit : ∀ m : ℕ, ∀ z : Fin m → Fin a → ℤ, (∀ j, D.Feasible d (z j)) →
    (∀ i, ∃ t, D.Free i t ∧ Tiny ((∑ j, D.read (z j) i) + t)) → m ≤ K

end Ports

def GraphPorts : Prop :=
  ∀ {I : Type} [Fintype I] {a n v K : ℕ} (D : Ports I a n) (G : Graph v a)
    (P : (Fin n → ℝ) → Prop), D.Valid (.graphic v G) K P → GraphDisplay K P

def OrderPorts : Prop :=
  ∀ {I : Type} [Fintype I] {a n v K : ℕ} (D : Ports I a n) (G : Graph v a)
    (P : (Fin n → ℝ) → Prop), D.Valid (.cographic v G) K P → OrderDisplay K P

def MatrixPorts : Prop :=
  ∀ {I : Type} [Fintype I] {a n r K : ℕ} (D : Ports I a n) (A : Matrix (Fin r) (Fin a) ℤ)
    (P : (Fin n → ℝ) → Prop), D.Valid (.matrix r A) K P → TypeDisplay K P

/-- After removing the exceptional incidences, represent all remaining
visible circuits at one bag by the local transfer data above. -/
def PortConstruction : Prop :=
  ∀ {N h b k n e K : ℕ} (S : GroupConstrainedIP.SignedTree N b k)
    (T : Matrix (Fin h) (Fin N) ℤ) (E : Matrix (Fin e) (Fin n) ℤ)
    (ρ : GroupConstrainedIP.Coordinates N k ≃ Fin n)
    (J : Finset (GroupConstrainedIP.Coordinates N k)) (home : Fin N → Fin b)
    (F : Finset (Fin N)), 0 < N → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    Gain.PackLimit T F K → SignedModel T S → TreeExtension T S E ρ J → Owns S home →
    ∀ u : Fin b, ∃ (Z : Finset (Fin n)) (D : Ports (Fin N ⊕ Fin k) (S.cols u) n),
      Z.card ≤ 3*K ∧ D.Valid (S.display u) K
        (fun y ↦ AtBag S T E ρ home F u y ∧ ∀ j ∈ Z, y j = 0)

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Counting opposite transfers in a conformal sum

The total trace is close to a multiple of a prescribed negative root.
We count summands with that exact trace whose entries also vanish on B.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

def Root (t : Transfer) : Prop := Tiny t ∧ t 0 + t 1 + t 2 = 0 ∧ t ≠ 0

def opposite {n m : ℕ} (f : Fin m → Fin n → ℤ) (π : Fin 3 → Fin n)
    (B : Finset (Fin n)) (t : Transfer) : Finset (Fin m) :=
  univ.filter fun i ↦ f i ∘ π = -t ∧ ∀ a ∈ B, f i a = 0

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Testing a trace at two positions

One entry of a root is positive and one is zero. If a balanced trace
has the opposite values there, balance forces the third entry as well.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

theorem Root.positions {t : Transfer} (h : Root t) :
    ∃ p r, t p = 1 ∧ t r = 0 := by
  have a := abs_le.mp (h.1 0)
  have b := abs_le.mp (h.1 1)
  have c := abs_le.mp (h.1 2)
  have bal := h.2.1
  have nz : t 0 ≠ 0 ∨ t 1 ≠ 0 ∨ t 2 ≠ 0 := by
    by_contra! eq
    exact h.2.2 (by funext j; fin_cases j <;> simp [eq.1, eq.2.1, eq.2.2])
  have one : ∃ p, t p = 1 := by
    by_contra! no
    have := no 0
    have := no 1
    have := no 2
    omega
  have zero : ∃ r, t r = 0 := by
    by_contra! no
    have := no 0
    have := no 1
    have := no 2
    omega
  obtain ⟨p, hp⟩ := one
  obtain ⟨r, hr⟩ := zero
  exact ⟨p, r, hp, hr⟩

theorem Root.opposite_of_entries {t v : Transfer} (h : Root t)
    {p r : Fin 3} (hp : t p = 1) (hr : t r = 0)
    (bal : v 0 + v 1 + v 2 = 0) (neg : v p = -1) (zero : v r = 0) : v = -t := by
  have sum := h.2.1
  have all : v 0 = -t 0 ∧ v 1 = -t 1 ∧ v 2 = -t 2 := by
    fin_cases p <;> fin_cases r <;> simp at hp hr neg zero <;> omega
  funext j
  fin_cases j <;> simp [all.1, all.2.1, all.2.2]

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Bounding the deficit in the opposite root count

An entry of minus one at the positive position is either counted
directly or charged to a nonzero entry at the zero position or on B.
Conformality bounds the absolute mass at the zero position.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

variable {n m : ℕ} {f : Fin m → Fin n → ℤ} {π : Fin 3 → Fin n}
  {B : Finset (Fin n)} {t : Transfer} {p r : Fin 3}

private theorem charge (root : Root t) (hp : t p = 1) (hr : t r = 0)
    (i : Fin m) (tiny : Tiny (f i ∘ π))
    (bal : f i (π 0) + f i (π 1) + f i (π 2) = 0) :
    -f i (π p) ≤ |f i (π r)| + (∑ a ∈ B, |f i a|) +
      (if i ∈ opposite f π B t then 1 else 0) := by
  have lo : -1 ≤ f i (π p) := (abs_le.mp (tiny p)).1
  have nn := abs_nonneg (f i (π r))
  have pos : 0 ≤ ∑ a ∈ B, |f i a| := sum_nonneg fun _ _ ↦ abs_nonneg _
  split
  · omega
  rename_i miss
  by_cases neg : f i (π p) = -1
  · by_cases zero : f i (π r) = 0
    · have eq : f i ∘ π = -t := root.opposite_of_entries hp hr bal neg zero
      have bad : ¬ ∀ a ∈ B, f i a = 0 := fun h ↦ miss (mem_filter.mpr ⟨mem_univ _, eq, h⟩)
      push Not at bad
      obtain ⟨a, ha, nz⟩ := bad
      have le := single_le_sum (f := fun j ↦ |f i j|) (fun j _ ↦ abs_nonneg _) ha
      have := abs_pos.mpr nz
      omega
    have := abs_pos.mpr zero
    omega
  omega

/-- The error allowance covers the two trace positions used in the
estimate and one contribution from each excluded coordinate. -/
theorem rootCount :
    ∀ {n m : ℕ} (f : Fin m → Fin n → ℤ) (π : Fin 3 → Fin n)
      (B : Finset (Fin n)) (t : Transfer) (C W : ℝ),
      Root t → 0 ≤ C → (∀ i, Tiny (f i ∘ π)) →
      (∀ i, f i (π 0) + f i (π 1) + f i (π 2) = 0) →
      (∀ a, ∑ i, |f i a| = |∑ i, f i a|) →
      (∀ j, |((∑ i, f i (π j) : ℤ) : ℝ) + W * (t j : ℝ)| ≤ C) →
      (∀ a ∈ B, ((∑ i, |f i a| : ℤ) : ℝ) ≤ C) →
      W ≤ ((B.card : ℝ) + 2) * C + ((opposite f π B t).card : ℝ) := by
  intro n m f π B t C W root _ tiny bal conform close cap
  obtain ⟨p, r, hp, hr⟩ := root.positions
  have count : -(∑ i, f i (π p)) ≤ (∑ i, |f i (π r)|) +
      (∑ a ∈ B, ∑ i, |f i a|) + ((opposite f π B t).card : ℤ) := by
    have total := sum_le_sum (s := univ) fun i _ ↦
      charge (B := B) root hp hr i (tiny i) (bal i)
    rw [sum_neg_distrib, sum_add_distrib, sum_add_distrib,
      sum_comm (s := univ) (t := B)] at total
    simpa [← sum_filter] using total
  have real : -((∑ i, f i (π p) : ℤ) : ℝ) ≤ ((∑ i, |f i (π r)| : ℤ) : ℝ) +
      (∑ a ∈ B, ((∑ i, |f i a| : ℤ) : ℝ)) + ((opposite f π B t).card : ℝ) := by
    exact_mod_cast count
  have bound : (∑ a ∈ B, ((∑ i, |f i a| : ℤ) : ℝ)) ≤ (B.card : ℝ) * C :=
    (sum_le_sum cap).trans_eq (by simp)
  have pos := (abs_le.mp (close p)).2
  rw [hp, Int.cast_one, mul_one] at pos
  have unused := close r
  rw [hr, Int.cast_zero, mul_zero, add_zero] at unused
  rw [conform, Int.cast_abs] at real
  linarith

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Localization of marked packing on cuts with three trace entries

An original coordinate has unit capacity. Auxiliary coordinates have
no capacity bound. A region restricts both kinds of coordinates.
Its boundary only needs to detect atoms meeting both shores.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain

variable {N n e : ℕ}

structure Arena (N n e : ℕ) where
  E : Matrix (Fin e) (Fin n) ℤ
  tu : E.IsTotallyUnimodular
  full : LinearIndependent ℚ (overQ E).row
  π : Fin N → Fin n
  c : Fin N → ℤ
  p : ℕ

namespace Arena

variable (D : Arena N n e)

def val (u : Fin n → ℤ) : ℤ := D.c ⬝ᵥ (u ∘ D.π)

structure Work (R : Finset (Fin n)) (u : Fin n → ℤ) : Prop where
  ker : D.E *ᵥ u = 0
  on : On R u
  pos : ∀ i, 0 ≤ u (D.π i)

def Item (R : Finset (Fin n)) (x : Fin N → ℤ) : Prop :=
  ∃ u, D.Work R u ∧ Atom D.E u ∧ ¬ (D.p : ℤ) ∣ D.val u ∧ u ∘ D.π = x

def Quiet (R : Finset (Fin n)) : Prop := ∀ u, D.Work R u → D.val u = 0

def Cap (R : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → Fin n → ℤ), (∀ j, D.Work R (f j) ∧ D.val (f j) ≠ 0) →
    (∀ i, ∑ j, f j (D.π i) ≤ 1) → m ≤ k

def Seal (R B : Finset (Fin n)) : Prop :=
  Disjoint R B ∧ ∀ u, Atom D.E u → (∀ a ∈ B, u a = 0) → On R u ∨ On Rᶜ u

def Center (d C : ℕ) : Prop :=
  ∃ h : Fin n → ℝ, realMatrix D.E *ᵥ h = 0 ∧
    (∀ i, 1 / (d : ℝ) ≤ h (D.π i) ∧ h (D.π i) ≤ 1) ∧ ∀ a, |h a| ≤ (C : ℝ)

def Balanced (σ : Fin 3 → Fin n) : Prop :=
  ∀ u : Fin n → ℤ, D.E *ᵥ u = 0 → u (σ 0) + u (σ 1) + u (σ 2) = 0

/-- Each cut has a left and right private region and an ordered boundary. -/
structure Gate where
  L : Finset (Fin n)
  R : Finset (Fin n)
  σ : Fin 3 → Fin n
  apart : Disjoint L R
  left : ∀ i, σ i ∉ L
  right : ∀ i, σ i ∉ R
  balance : D.Balanced σ
  split : ∀ u : Fin n → ℤ, D.E *ᵥ u = 0 → u ∘ σ = 0 →
    ∃ v w, D.E *ᵥ v = 0 ∧ D.E *ᵥ w = 0 ∧ On L v ∧ On R w ∧ v + w = u

def Through (R : Finset (Fin n)) (σ : Fin 3 → Fin n) (t : Transfer)
    (x : Fin N → ℤ) : Prop :=
  ∃ u, D.Work R u ∧ Atom D.E u ∧ ¬ (D.p : ℤ) ∣ D.val u ∧ u ∘ D.π = x ∧ u ∘ σ = t

def Single (cuts : Set D.Gate) (R : Finset (Fin n)) : Prop :=
  ∀ g ∈ cuts, D.Quiet (R ∩ g.L) ∨ D.Quiet (R ∩ g.R)

end Arena

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Restriction at a gate with zero trace

A zero-trace atom splits into two disjoint restrictions. Indivisibility
puts it on just one private side. Adding the three trace positions to
the old boundary therefore seals both new regions.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.Localize

open Finset Matrix Gain

variable {N n e : ℕ} {D : Arena N n e} {R B : Finset (Fin n)}

theorem atom_side (g : D.Gate) {u : Fin n → ℤ} (atom : Atom D.E u)
    (zero : u ∘ g.σ = 0) : On g.L u ∨ On g.R u := by
  obtain ⟨v, w, ker, _, left, right, eq⟩ := g.split u atom.ker zero
  have keep (a) : v a = 0 ∨ v a = u a := by
    by_cases ha : a ∈ g.L
    · right
      rw [← eq, Pi.add_apply, right a (disjoint_left.mp g.apart ha), add_zero]
    · exact Or.inl (left a ha)
  rcases atom.indiv v ker keep with gone | all
  · rw [gone, zero_add] at eq
    exact Or.inr (eq ▸ right)
  · exact Or.inl (all ▸ left)

theorem on_both {A : Finset (Fin n)} {u : Fin n → ℤ} (r : On R u) (a : On A u) :
    On (R ∩ A) u := by
  intro j hj
  by_cases h : j ∈ R
  · exact a j (fun ha ↦ hj (mem_inter.mpr ⟨h, ha⟩))
  · exact r j h

def boundary (B : Finset (Fin n)) (g : D.Gate) := B ∪ univ.image g.σ

theorem boundary_card (B : Finset (Fin n)) (g : D.Gate) :
    (boundary B g).card ≤ B.card + 3 := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact card_image_le.trans (by simp)

theorem seal_side (sealed : D.Seal R B) (g : D.Gate) (A : Finset (Fin n))
    (side : A = g.L ∨ A = g.R) : D.Seal (R ∩ A) (boundary B g) := by
  constructor
  · apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨hr, ha⟩ := mem_inter.mp hx
    rcases mem_union.mp hb with h | h
    · exact disjoint_left.mp sealed.1 hr h
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    rcases side with rfl | rfl
    · exact g.left j ha
    · exact g.right j ha
  · intro u atom zero
    have trace : u ∘ g.σ = 0 :=
      funext fun j ↦ zero _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
    have outside (h : On Rᶜ u) : On (R ∩ A)ᶜ u := by
      intro a ha
      have ha' : a ∈ R ∩ A := by simpa using ha
      exact h a (by simpa using (mem_inter.mp ha').1)
    rcases sealed.2 u atom (fun a ha ↦ zero a (mem_union_left _ ha)) with onR | offR
    · have other {C : Finset (Fin n)} (disj : Disjoint A C) (onC : On C u) :
          On (R ∩ A)ᶜ u := by
        intro a ha
        have ha' : a ∈ R ∩ A := by simpa using ha
        exact onC _ (disjoint_left.mp disj (mem_inter.mp ha').2)
      rcases atom_side g atom trace with left | right <;> rcases side with eq | eq
      · exact Or.inl (on_both onR (eq.symm ▸ left))
      · exact Or.inr (other (eq.symm ▸ g.apart.symm) left)
      · exact Or.inr (other (eq.symm ▸ g.apart) right)
      · exact Or.inl (on_both onR (eq.symm ▸ right))
    · exact Or.inr (outside offR)

end GroupOptimization.DeltaModularIP.Shared.Packing.Localize

/-!
# The remaining single-node input for marked circuits

The original coordinates may be reoriented independently. The signed
tree interprets them in its own orientation. The trace coordinates
retain their given signs. Every incident side has value zero on
all nonnegative solutions private to that side in the region.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Matrix Finset GroupConstrainedIP Gain
open scoped Classical

variable {N n e b l : ℕ} (D : Arena N n e)

structure Layout (b l : ℕ) where
  S : SignedTree N b l
  valid : S.Valid
  home : Fin N → Fin b
  own : Owns S home
  ρ : Coordinates N l ≃ Fin n
  orig : D.π = ρ ∘ Sum.inl
  J : Finset (Coordinates N l)
  aux : ∀ i : Fin N, Sum.inl i ∉ J
  sign : Fin n → ℤ
  unit : ∀ a, |sign a| = 1
  fixed : ∀ j i, sign (ρ (.inr (j,i))) = 1
  read : ∀ u : Fin n → ℤ, D.E *ᵥ u = 0 ↔
    Joint S univ ((sign * u) ∘ ρ) ∧ ∀ a ∈ J, u (ρ a) = 0

namespace Layout

variable {D} (L : Layout D b l)

def trace (j : Fin l) (i : Fin 3) := L.ρ (.inr (j,i))

/-- Original coordinates in the chosen nodes and internal traces.
The link j itself is excluded. -/
def side (U : Finset (Fin b)) (j : Fin l) : Finset (Fin n) :=
  univ.filter fun a ↦ Sum.elim (fun i ↦ L.home i ∈ U)
    (fun z : Fin l × Fin 3 ↦ z.1 ≠ j ∧ L.S.tree.parent z.1 ∈ U) (L.ρ.symm a)

def Sink (R : Finset (Fin n)) (u : Fin b) : Prop :=
  ∀ j, L.S.incident u j → D.Quiet (R ∩ L.side (wing L.S u j) j)

end Layout

def Arena.Rule {G : Type} [AddCommGroup G] (label : (Fin N → ℤ) →+ G) : Prop :=
  ∀ u, D.Work univ u → (∀ i, u (D.π i) = 0 ∨ u (D.π i) = 1) →
    label (u ∘ D.π) = 0 → D.val u = 0

/-- The centre may be any node of a valid pinned layout.
The disjoint packing limit, boundary size and group order are fixed. -/
def QuietPacking : Prop :=
  ∀ d C k s q p : ℕ, 0 < d → p.Prime → ∃ a : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
    ∀ {N n e b l : ℕ} (D : Arena N n e) (L : Layout D b l) (label : (Fin N → ℤ) →+ G),
      D.p = p → D.Rule label → D.Center d C →
      ∀ R B, D.Seal R B → B.card ≤ s → D.Cap R k →
      ∀ u, L.Sink R u → Packed (D.Item R) a

def LayoutPacking : Prop :=
  ∀ d C k q p : ℕ, 0 < d → p.Prime → ∃ a : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
    ∀ {N n e b l : ℕ} (D : Arena N n e) (_ : Layout D b l) (label : (Fin N → ℤ) →+ G),
      D.p = p → D.Rule label → D.Center d C → D.Cap univ k → Packed (D.Item univ) a

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # The partition of the original labels at one node -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset GroupConstrainedIP Assembly
open scoped Classical

variable {N b k : ℕ} {S : SignedTree N b k}

structure Hub (S : SignedTree N b k) where
  u : Fin b
  home : Fin N → Fin b
  F : Finset (Fin N)
  J : Finset (Coordinates N k)
  valid : S.Valid
  owns : Owns S home
  aux : ∀ i : Fin N, Sum.inl i ∉ J

namespace Hub

variable (H : Hub S)

theorem no_center {j : Fin k} (h : S.incident H.u j) : H.u ∉ wing S H.u j := by
  rcases h with h|h
  · rw [← h]
    simp [wing, S.tree.distinct j, S.tree.outside j]
  · rw [← h]
    simp [wing, S.tree.inside j]

theorem other {j : Fin k} (h : S.incident H.u j) :
    ∃ v ∈ wing S H.u j, S.incident v j := by
  rcases h with h|h
  · rw [← h]
    exact ⟨_, by simpa [wing, S.tree.distinct j] using S.tree.inside j, Or.inr rfl⟩
  · rw [← h]
    exact ⟨_, by simpa [wing] using S.tree.outside j, Or.inl rfl⟩

theorem cut {j l : Fin k} (ne : j ≠ l) :
    S.tree.parent l ∈ wing S H.u j ↔ S.tree.child l ∈ wing S H.u j := by
  unfold wing
  split
  · simp [S.tree.cut j l ne]
  · exact S.tree.cut j l ne

theorem unique {v : Fin b} (hv : v ≠ H.u) :
    ∃! j, S.incident H.u j ∧ v ∈ wing S H.u j := by
  by_cases hd : v ∈ S.tree.down H.u
  · obtain ⟨j, hj, mem⟩ := S.tree.split hd hv
    have ne : S.tree.child j ≠ H.u := hj ▸ S.tree.distinct j
    refine ⟨j, ⟨Or.inl hj, by simpa [wing, ne]⟩, ?_⟩
    rintro l ⟨hp|hc, hm⟩
    · have nl : S.tree.child l ≠ H.u := hp ▸ S.tree.distinct l
      by_contra h
      exact disjoint_left.mp (S.tree.siblings (hp.trans hj.symm) h)
        (by simpa [wing, nl] using hm) mem
    · exact False.elim ((mem_compl.mp (by simpa [wing, hc] using hm :
        v ∈ (S.tree.branch l)ᶜ)) ((S.tree.mem_down.mp hd) l hc))
  · rw [S.tree.mem_down] at hd
    push Not at hd
    obtain ⟨j, hj, hn⟩ := hd
    refine ⟨j, ⟨Or.inr hj, by simp [wing, hj, hn]⟩, ?_⟩
    rintro l ⟨hp|hc, hm⟩
    · have nl : S.tree.child l ≠ H.u := hp ▸ S.tree.distinct l
      exact False.elim (hn (S.tree.nested (hj.trans hp.symm) (by simpa [wing, nl] using hm)))
    · exact S.tree.injective (hc.trans hj.symm)

def edge (v : Fin b) (hv : v ≠ H.u) : Fin k := (H.unique hv).exists.choose

theorem edge_spec {v : Fin b} (hv : v ≠ H.u) :
    S.incident H.u (H.edge v hv) ∧ v ∈ wing S H.u (H.edge v hv) :=
  (H.unique hv).exists.choose_spec

theorem edge_eq {v : Fin b} (hv : v ≠ H.u) {j : Fin k} (hj : S.incident H.u j)
    (hm : v ∈ wing S H.u j) : H.edge v hv = j :=
  (H.unique hv).unique (H.edge_spec hv) ⟨hj, hm⟩

def owner (i : Fin N) : Fin N ⊕ Fin k :=
  if h : H.home i = H.u then .inl i else .inr (H.edge (H.home i) h)

theorem own_left {i a : Fin N} : H.owner i = .inl a ↔ i = a ∧ H.home i = H.u := by
  unfold owner
  split <;> simp_all

theorem own_right {i : Fin N} {j : Fin k} :
    H.owner i = .inr j ↔ S.incident H.u j ∧ H.home i ∈ wing S H.u j := by
  unfold owner
  split
  next h => simp only [h, Sum.inl_ne_inr, false_iff, not_and]; exact H.no_center
  next h =>
    rw [Sum.inr.injEq]
    exact ⟨fun e ↦ e ▸ H.edge_spec h, fun ⟨hj, hm⟩ ↦ H.edge_eq h hj hm⟩

end Hub

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Reusing the signed decomposition theorem of Paper II -/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Gain Matrix GroupConstrainedIP

theorem signedModels :
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), 0 < N → T.IsTotallyUnimodular →
      ∃ (b k : ℕ) (S : SignedTree N b k), SignedModel T S := by
  intro N h T hn tu
  obtain ⟨_,_,_,_,trees⟩ := signedDecomposition
  obtain ⟨b,k,S,_,_,_,_,_,_,_,valid,hz,hr⟩ := trees h N T hn tu
  exact ⟨b,k,S,valid,hz,hr⟩

variable {N h b k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {S : SignedTree N b k}

theorem SignedModel.real_image (s : SignedModel T S) (z : Fin N → ℝ) :
    realMatrix T *ᵥ z = 0 ↔
      ∃ x : Coordinates N k → ℝ, Joint S univ x ∧ x ∘ Sum.inl = z := by
  rw [s.real]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨Sum.elim z (Function.uncurry q),?_,rfl⟩
    intro u _
    obtain ⟨y,hk,hy,matchTrace⟩ := hq u
    exact ⟨y,hk,hy,fun j hj i ↦ congrFun (matchTrace j hj) i⟩
  rintro ⟨x,hx,rfl⟩
  refine ⟨fun j i ↦ x (.inr (j,i)),?_⟩
  intro u
  obtain ⟨y,hk,hy,matchTrace⟩ := hx u (mem_univ _)
  exact ⟨y,hk,hy,fun j hj ↦ funext (matchTrace j hj)⟩

end GroupOptimization.DeltaModularIP.Shared.Packing
