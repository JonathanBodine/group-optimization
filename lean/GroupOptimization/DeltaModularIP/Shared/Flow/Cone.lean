import GroupOptimization.DeltaModularIP.Shared.FiniteLP.OptionalLP
import GroupOptimization.DeltaModularIP.Shared.Gain.Complement
import GroupOptimization.GroupConstrainedIP.Lemmas.SignedPrice

/-! # The unary and degree bounds for balanced incidence pieces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V]

def Limited (w : I → V → ℤ) (c : ℕ) : Prop :=
  ∀ A : Finset (Finset I), (∀ X ∈ A, X.Nonempty ∧ ∑ i ∈ X, w i = 0) →
    (∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint X Y) → A.card ≤ c

def mass (x : V → ℤ) : ℤ := ∑ v, |x v|

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Coarsening partitions of the pieces

Choose a partition with the fewest blocks subject to a predicate on
each block. A union of two or more of its blocks cannot satisfy that
predicate, since it would replace all of them by a single block.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PieceBound

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {A : Finset (Finset I)}

structure Blocks (A : Finset (Finset I)) : Prop where
  nonempty : ∀ X ∈ A, X.Nonempty
  disjoint : (A : Set (Finset I)).PairwiseDisjoint id
  cover : A.biUnion id = univ

theorem Blocks.total (h : Blocks A) {M : Type} [AddCommMonoid M] (f : I → M) :
    ∑ X ∈ A, ∑ i ∈ X, f i = ∑ i, f i := by
  rw [← h.cover, sum_biUnion h.disjoint]
  rfl

theorem Blocks.merge (h : Blocks A) {G : Finset (Finset I)} (sub : G ⊆ A) (ne : G.Nonempty) :
    Blocks (insert (G.biUnion id) (A \ G)) := by
  have away (X) (hx : X ∈ A \ G) : Disjoint (G.biUnion id) X := by
    obtain ⟨ha, hg⟩ := mem_sdiff.mp hx
    refine disjoint_left.mpr fun i hi ix ↦ ?_
    obtain ⟨Y, hy, iy⟩ := mem_biUnion.mp hi
    exact disjoint_left.mp (h.disjoint (sub hy) ha (fun eq ↦ hg (eq ▸ hy))) iy ix
  constructor
  · intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨Y, hy⟩ := ne
      obtain ⟨i, hi⟩ := h.nonempty Y (sub hy)
      exact ⟨i, mem_biUnion.mpr ⟨Y, hy, hi⟩⟩
    exact h.nonempty X (mem_sdiff.mp hx).1
  · intro X hx Y hy diff
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact (diff rfl).elim
    · exact away _ hy
    · exact (away _ hx).symm
    exact h.disjoint (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 diff
  refine eq_univ_of_forall fun i ↦ ?_
  obtain ⟨X, hx, hi⟩ := mem_biUnion.mp (show i ∈ A.biUnion id by rw [h.cover]; exact mem_univ _)
  by_cases xg : X ∈ G
  · exact mem_biUnion.mpr ⟨_, mem_insert_self .., mem_biUnion.mpr ⟨X, xg, hi⟩⟩
  exact mem_biUnion.mpr ⟨X, mem_insert_of_mem (mem_sdiff.mpr ⟨hx, xg⟩), hi⟩

theorem minimal (P : Finset I → Prop) (single : ∀ i, P {i}) :
    ∃ A : Finset (Finset I), Blocks A ∧ (∀ X ∈ A, P X) ∧
      ∀ G ⊆ A, P (G.biUnion id) → G.card ≤ 1 := by
  classical
  let good := fun A : Finset (Finset I) ↦ Blocks A ∧ ∀ X ∈ A, P X
  let S := univ.filter good
  have ne : S.Nonempty := by
    refine ⟨univ.image (fun i : I ↦ {i}), mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · intro X hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact singleton_nonempty i
    · intro X hx Y hy diff
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      simpa [Function.onFun] using diff
    · exact eq_univ_of_forall fun i ↦ mem_biUnion.mpr
        ⟨{i}, mem_image_of_mem _ (mem_univ i), mem_singleton_self i⟩
    intro X hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact single i
  obtain ⟨A, ha, min⟩ := S.exists_min_image card ne
  obtain ⟨parts, ok⟩ := (mem_filter.mp ha).2
  refine ⟨A, parts, ok, fun G sub hg ↦ ?_⟩
  by_cases hn : G.Nonempty
  · have h := min (insert (G.biUnion id) (A \ G)) (mem_filter.mpr
      ⟨mem_univ _, parts.merge sub hn, fun X hx ↦ (mem_insert.mp hx).elim
        (fun eq ↦ eq.symm ▸ hg) (fun h ↦ ok _ (mem_sdiff.mp h).1)⟩)
    have le := h.trans (card_insert_le _ _)
    rw [card_sdiff_of_subset sub] at le
    have := card_le_card sub
    omega
  simp [not_nonempty_iff_eq_empty.mp hn]

end GroupOptimization.DeltaModularIP.Shared.Flow.PieceBound

/-! # Short cancellations at a single coordinate

A nonzero balanced family contains opposite signs. When the entries
are bounded by two, these signs either cancel or leave a unit
imbalance. A third entry against the imbalance yields a cancelling
pair or a cancelling triple.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PieceBound

open Finset

variable {J : Type} {A : Finset J} {x : J → ℤ}

theorem opposite (zero : ∑ i ∈ A, x i = 0) (nz : ∃ i ∈ A, x i ≠ 0) :
    (∃ i ∈ A, 0 < x i) ∧ (∃ j ∈ A, x j < 0) := by
  obtain ⟨i, hi, ne⟩ := nz
  constructor
  · by_contra! none
    exact ne ((sum_eq_zero_iff_of_nonpos none).mp zero i hi)
  by_contra! none
  exact ne ((sum_eq_zero_iff_of_nonneg none).mp zero i hi)

private theorem pair [DecidableEq J] {i j : J} (hi : i ∈ A) (hj : j ∈ A)
    (ne : i ≠ j) (nz : x i ≠ 0) (eq : x i + x j = 0) :
    ∃ G ⊆ A, 1 < G.card ∧ G.card ≤ 3 ∧ (∀ k ∈ G, x k ≠ 0) ∧ ∑ k ∈ G, x k = 0 := by
  refine ⟨{i,j}, by simp [insert_subset_iff, hi, hj], by simp [ne], by simp [ne], ?_,
    by simp [ne, eq]⟩
  have : x j ≠ 0 := by omega
  simp [nz, this]

theorem cancel (zero : ∑ i ∈ A, x i = 0) (small : ∀ i ∈ A, |x i| ≤ 2)
    (nz : ∃ i ∈ A, x i ≠ 0) :
    ∃ G ⊆ A, 1 < G.card ∧ G.card ≤ 3 ∧ (∀ k ∈ G, x k ≠ 0) ∧ ∑ k ∈ G, x k = 0 := by
  classical
  obtain ⟨⟨i, hi, pi⟩, ⟨j, hj, nj⟩⟩ := opposite zero nz
  have ne : i ≠ j := fun h ↦ pi.not_ge (h.symm ▸ nj.le)
  by_cases eq : x i + x j = 0
  · exact pair hi hj ne pi.ne' eq
  let R := (A.erase i).erase j
  have total : ∑ k ∈ R, x k = 0 - x i - x j := by
    rw [show R = (A.erase i).erase j from rfl, sum_erase_eq_sub (mem_erase.mpr ⟨ne.symm,hj⟩),
      sum_erase_eq_sub hi, zero]
  have third : ∃ k ∈ R, (x i + x j < 0 ∧ 0 < x k) ∨ (0 < x i + x j ∧ x k < 0) := by
    by_contra! none
    rcases lt_or_gt_of_ne eq with lt | gt
    · have le : ∑ k ∈ R, x k ≤ 0 := sum_nonpos fun k hk ↦ by have := none k hk; tauto
      omega
    have le : 0 ≤ ∑ k ∈ R, x k := sum_nonneg fun k hk ↦ by have := none k hk; tauto
    omega
  obtain ⟨k, hk, sign⟩ := third
  obtain ⟨kj, hk⟩ := mem_erase.mp hk
  obtain ⟨ki, hk⟩ := mem_erase.mp hk
  have kn : x k ≠ 0 := by omega
  by_cases ik : x k + x i = 0
  · exact pair hk hi ki kn ik
  by_cases jk : x k + x j = 0
  · exact pair hk hj kj kn jk
  have := abs_le.mp (small i hi)
  have := abs_le.mp (small j hj)
  have := abs_le.mp (small k hk)
  have sum : x k + (x i + x j) = 0 := by omega
  exact ⟨{k,i,j}, by simp [insert_subset_iff,hk,hi,hj], by simp [ki,kj,ne], by simp [ki,kj,ne],
    by simp [kn,pi.ne',nj.ne], by simp [ki,kj,ne,sum]⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.PieceBound

/-! # Cancelling a set of coordinates

A block has a fixed charge from its pieces and a variable cost from
its remaining absolute entries. Merging blocks with opposite signs
saves at least two units on one coordinate. Thus a minimum partition
has no nonzero entries on the tracked coordinates. A fully balanced
block may use a larger budget, needed for the last cancellation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PieceBound

open Finset

variable {I V : Type} [DecidableEq I] [DecidableEq V]

private theorem saving (R : Finset V) (x y : V → ℤ) {v : V} (hv : v ∈ R)
    (pos : 0 < x v) (neg : y v < 0) :
    (∑ u ∈ R, |(x+y) u|) + 2 ≤ (∑ u ∈ R, |x u|) + ∑ u ∈ R, |y u| := by
  have rest : (∑ u ∈ R.erase v, |(x+y) u|) ≤
      (∑ u ∈ R.erase v, |x u|) + ∑ u ∈ R.erase v, |y u| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun u _ ↦ abs_add_le _ _
  rw [← add_sum_erase _ (fun u ↦ |(x+y) u|) hv, ← add_sum_erase _ (fun u ↦ |x u|) hv,
    ← add_sum_erase _ (fun u ↦ |y u|) hv, Pi.add_apply, abs_eq_max_neg, abs_of_pos pos,
    abs_of_neg neg]
  omega

variable (w : I → V → ℤ) (τ : I → ℤ) (R : Finset V) (K : ℤ)

def Allowed (X : Finset I) : Prop :=
  ((∑ i ∈ X, τ i) + (∑ v ∈ R, |(∑ i ∈ X, w i) v|) ≤ 2) ∨
  ((∑ i ∈ X, τ i) ≤ K ∧ (∑ i ∈ X, w i) = 0)

omit [DecidableEq I] [DecidableEq V] in
theorem tight {X : Finset I} (ok : Allowed w τ R K X) (nz : (∑ i ∈ X, w i) ≠ 0) :
    (∑ i ∈ X, τ i) + (∑ v ∈ R, |(∑ i ∈ X, w i) v|) ≤ 2 :=
  ok.resolve_right fun h ↦ nz h.2

private theorem merge {X Y : Finset I} {v : V} (hv : v ∈ R)
    (hx : Allowed w τ R K X) (hy : Allowed w τ R K Y) (disj : Disjoint X Y)
    (pos : 0 < (∑ i ∈ X, w i) v) (neg : (∑ i ∈ Y, w i) v < 0) :
    Allowed w τ R K (X ∪ Y) := by
  have bx := tight w τ R K hx (fun e ↦ pos.ne' (congrFun e v))
  have by' := tight w τ R K hy (fun e ↦ neg.ne (congrFun e v))
  have save := saving R _ _ hv pos neg
  left
  rw [sum_union disj, sum_union disj]
  omega

variable [Fintype I]

theorem condense (small : ∀ i, τ i + (∑ v ∈ R, |w i v|) ≤ 2) (zero : ∑ i, w i = 0) :
    ∃ A : Finset (Finset I), Blocks A ∧ (∀ X ∈ A, Allowed w τ R K X) ∧
      (∀ G ⊆ A, Allowed w τ R K (G.biUnion id) → G.card ≤ 1) ∧
      ∀ X ∈ A, ∀ v ∈ R, (∑ i ∈ X, w i) v = 0 := by
  obtain ⟨A, h, ok, few⟩ := minimal (Allowed w τ R K)
    (fun i ↦ Or.inl (by simpa using small i))
  refine ⟨A, h, ok, few, ?_⟩
  intro X hx v hv
  by_contra nz
  have sum : (∑ Y ∈ A, (∑ i ∈ Y, w i) v) = 0 := by
    rw [← Finset.sum_apply, h.total, zero, Pi.zero_apply]
  obtain ⟨⟨Y, hy, pos⟩, ⟨Z, hz, neg⟩⟩ := opposite sum ⟨X, hx, nz⟩
  have ne : Y ≠ Z := by rintro rfl; omega
  have bound := merge w τ R K hv (ok Y hy) (ok Z hz) (h.disjoint hy hz ne) pos neg
  have le := few {Y,Z} (by simp [insert_subset_iff, hy, hz]) (by simpa using bound)
  simp [ne] at le

end GroupOptimization.DeltaModularIP.Shared.Flow.PieceBound

/-! # The final coordinate

Track the absolute incidence at a distinguished vertex as the charge
of each piece. After all other coordinates cancel, each unbalanced
block has charge at most two and its remaining entry is bounded by
its charge. A cancelling pair or triple would merge into a balanced
block of charge at most six, contradicting minimality.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.PieceBound

open Finset

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    {w : I → V → ℤ} {A : Finset (Finset I)} {v : V}

private theorem final_cancel (parts : Blocks A)
    (last : ∀ X ∈ A, ∀ u ∈ univ.erase v, (∑ i ∈ X, w i) u = 0)
    {G : Finset (Finset I)} (sub : G ⊆ A)
    (zero : ∑ X ∈ G, (∑ i ∈ X, w i) v = 0) : ∑ i ∈ G.biUnion id, w i = 0 := by
  rw [sum_biUnion (parts.disjoint.subset (coe_subset.mpr sub))]
  funext u
  rw [Finset.sum_apply, Pi.zero_apply]
  by_cases eq : u = v
  · subst u
    exact zero
  exact sum_eq_zero fun X hx ↦ last X (sub hx) u (mem_erase.mpr ⟨eq, mem_univ _⟩)

theorem degree_blocks (small : ∀ i, mass (w i) ≤ 2) (zero : ∑ i, w i = 0) (v : V) :
    ∃ A : Finset (Finset I), Blocks A ∧ (∀ X ∈ A, ∑ i ∈ X, w i = 0) ∧
      ∀ X ∈ A, ∑ i ∈ X, |w i v| ≤ 6 := by
  let τ (i) := |w i v|
  let R := univ.erase v
  have local_bound (i) : τ i + (∑ u ∈ R, |w i u|) ≤ 2 :=
    (add_sum_erase univ (fun u ↦ |w i u|) (mem_univ v)).trans_le (small i)
  obtain ⟨A, parts, ok, few, last⟩ := condense w τ R 6 local_bound zero
  have light (X) (hx : X ∈ A) (ne : (∑ i ∈ X, w i) v ≠ 0) : ∑ i ∈ X, τ i ≤ 2 := by
    have bound := tight w τ R 6 (ok _ hx) (fun eq ↦ ne (congrFun eq v))
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)).trans bound
  have entry (X) (hx : X ∈ A) : |(∑ i ∈ X, w i) v| ≤ 2 := by
    by_cases ne : (∑ i ∈ X, w i) v = 0
    · simp [ne]
    rw [Finset.sum_apply]
    exact (abs_sum_le_sum_abs _ _).trans (light X hx ne)
  have total : ∑ X ∈ A, (∑ i ∈ X, w i) v = 0 := by
    rw [← Finset.sum_apply, parts.total, zero, Pi.zero_apply]
  have all (X) (hx : X ∈ A) : (∑ i ∈ X, w i) v = 0 := by
    by_contra ne
    obtain ⟨G, sub, many, size, active, sum⟩ := cancel total entry ⟨X, hx, ne⟩
    refine many.not_ge (few G sub (.inr ⟨?_, final_cancel parts last sub sum⟩))
    rw [sum_biUnion (parts.disjoint.subset (coe_subset.mpr sub))]
    calc
      _ ≤ ∑ _ ∈ G, (2 : ℤ) := sum_le_sum fun Y hy ↦ light Y (sub hy) (active Y hy)
      _ ≤ 6 := by rw [sum_const, nsmul_eq_mul]; omega
  refine ⟨A, parts, ?_, ?_⟩
  · intro X hx
    funext u
    by_cases e : u = v
    · subst u
      exact all X hx
    exact last X hx u (mem_erase.mpr ⟨e, mem_univ _⟩)
  intro X hx
  change ∑ i ∈ X, τ i ≤ 6
  rcases ok X hx with h | h
  · have := sum_nonneg (s := R) (fun u _ ↦ abs_nonneg ((∑ i ∈ X, w i) u))
    omega
  exact h.1

end GroupOptimization.DeltaModularIP.Shared.Flow.PieceBound

/-! # Charge and incidence bounds for balanced pieces

Count the balanced blocks of each partition by the packing limit.
For the mass deficit all coordinates can be cancelled together. For
incidence, reserve one coordinate for the final cancellation.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset

namespace PieceBound

variable {I V : Type} [Fintype I] [DecidableEq I] {w : I → V → ℤ}
    {A : Finset (Finset I)} {c : ℕ}

theorem estimate (lim : Limited w c) (parts : Blocks A) (zero : ∀ X ∈ A, ∑ i ∈ X, w i = 0)
    (τ : I → ℤ) (K : ℤ) (pos : 0 ≤ K) (small : ∀ X ∈ A, ∑ i ∈ X, τ i ≤ K) :
    ∑ i, τ i ≤ K * (c : ℤ) := by
  have count := lim A (fun X hx ↦ ⟨parts.nonempty _ hx, zero _ hx⟩)
    (fun _ hx _ hy ne ↦ parts.disjoint hx hy ne)
  rw [← parts.total τ]
  refine (sum_le_sum small).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast count) pos

end PieceBound

theorem pieceBound :
    open Matrix in
    open scoped Classical in
    ∀ {I V : Type} [Fintype I] [Fintype V] (w : I → V → ℤ) (c : ℕ),
      (∀ i, mass (w i) ≤ 2) → ∑ i, w i = 0 → Limited w c →
        (∑ i, (2 - mass (w i)) ≤ 2 * (c : ℤ)) ∧
          ∀ v, ∑ i, |w i v| ≤ 6 * (c : ℤ) := by
  classical
  intro I V _ _ w c small zero lim
  constructor
  · let τ i := 2 - mass (w i)
    obtain ⟨A, parts, ok, _, vanish⟩ := PieceBound.condense w τ univ 2
      (fun i ↦ by simp [τ, mass]) zero
    have bal (X) (hx : X ∈ A) : ∑ i ∈ X, w i = 0 :=
      funext fun v ↦ vanish X hx v (mem_univ v)
    refine PieceBound.estimate lim parts bal τ 2 (by decide) ?_
    intro X hx
    rcases ok X hx with bound | bound
    · rw [bal X hx] at bound
      simpa using bound
    exact bound.1
  intro v
  obtain ⟨A, parts, bal, bound⟩ := PieceBound.degree_blocks small zero v
  exact PieceBound.estimate lim parts bal (fun i ↦ |w i v|) 6 (by decide) bound

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Signed pairs and their directed two-sheeted lift -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

abbrev State (V : Type) := V × Bool

def mate {V : Type} (x : State V) : State V := (x.1,!x.2)

def sgn (b : Bool) : ℤ := if b then 1 else -1

structure Dart (V : Type) where
  tail : State V
  head : State V
  diff : tail.1 ≠ head.1

variable {V I : Type}

def atom (x : State V) (v : V) : ℤ := if v = x.1 then sgn x.2 else 0

def Dart.val (e : Dart V) : V → ℤ := atom e.tail - atom e.head

def Dart.Goes (e : Dart V) (x y : State V) : Prop :=
  (x = e.tail ∧ y = e.head) ∨ (x = mate e.head ∧ y = mate e.tail)

def lift (L : Set (Dart V)) : Gain.Mirror (State V) where
  rev := mate
  inv := by rintro ⟨v,b⟩; simp [mate]
  adj x y := ∃ e, e ∈ L ∧ (e.Goes x y ∨ e.Goes y x)
  symm := by rintro u v ⟨e,h,g⟩; exact ⟨e,h,g.symm⟩
  flip := by
    rintro u v ⟨e,h,g⟩
    have aux {x y} (a : e.Goes x y) : e.Goes (mate y) (mate x) := by
      rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl (by simp [mate])
    exact ⟨e,h,g.elim (fun a ↦ Or.inr (aux a)) (fun a ↦ Or.inl (aux a))⟩
  free := by rintro ⟨u,b⟩ _ _; cases b <;> simp [mate]

def Values (f : I → Dart V) (i : I) : V → ℤ := (f i).val

def Ordered (f : I → Dart V) (X : Finset V) : Prop :=
  ∃ τ : State V → ℕ, Function.Injective τ ∧
    ∀ i x y, (f i).Goes x y → x.1 ∉ X → y.1 ∉ X → τ x < τ y

def Degree [Fintype I] (f : I → Dart V) (d : ℕ) : Prop :=
  ∀ v, ∑ i, |Values f i v| ≤ (d : ℤ)

def Signs (η : V → ℤ) : Prop := ∀ v, |η v| = 1

def PhysicalFeedback : Prop :=
  ∀ p d c : ℕ, 0 < d → ∃ k : ℕ, ∀ {I V : Type} [Fintype I] [Fintype V] (f : I → Dart V),
    (lift (Set.range f)).Pack univ p → Degree f d → Limited (Values f) c →
      ∃ X : Finset V, X.card ≤ k ∧ Ordered f X

def BalancedDeletion : Prop :=
  ∀ p d c b : ℕ, 0 < d → ∃ K : ℕ, ∀ {I V : Type} [Fintype I] [Fintype V] (f : I → Dart V),
    (lift (Set.range f)).Pack univ p → Degree f d → Limited (Values f) c →
    mass (∑ i, Values f i) ≤ b →
      ∃ η : V → ℤ, Signs η ∧ ∑ i, |η ⬝ᵥ Values f i| ≤ (K : ℤ)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Regularity from unimodular exports on private circuits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open Circuits Cap

variable {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ)

def SmallExports : Prop := ∀ z, Circuit (null M) z → mass (P *ᵥ z) ≤ 2

def DirectedExports : Prop :=
  ∃ η : Fin r → ℤ, Signs η ∧ ∀ z, Circuit (null M) z → η ⬝ᵥ (P *ᵥ z) = 0

def TUExports : Prop :=
  ∀ {J : Type} [Fintype J] (f : J → Fin N → ℤ), (∀ j, Circuit (null M) (f j)) →
    (Matrix.of fun i j ↦ (P *ᵥ f j) i).IsTotallyUnimodular

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Switching an entire partition of balanced pieces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V]

def Allowed (L : Set (Dart V)) (x : V → ℤ) : Prop :=
  mass x ≤ 2 ∧ (mass x = 2 → ∃ e ∈ L, e.val = x)

def SwitchPieces : Prop :=
  ∀ s c : ℕ, ∃ k : ℕ, ∀ {V I : Type} [Fintype V] [Fintype I]
    (L : Set (Dart V)), (lift L).Pack univ s →
    ∀ w : I → V → ℤ, (∀ i, Allowed L (w i)) → ∑ i, w i = 0 → Limited w c →
      ∃ η : V → ℤ, Signs η ∧ ∑ i, |η ⬝ᵥ w i| ≤ (k : ℤ)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Restricting the signed pairs

Deleting darts can only remove walks in the lift. Reindexing the
piece vectors by an injection preserves disjointness and the sums
of all subfamilies, so it also preserves the packing limit.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset

variable {I J V : Type} {L R : Set (Dart V)} {s c : ℕ}

private theorem lift_walk {S : Finset (State V)} {n : ℕ} {x y : State V}
    (sub : R ⊆ L) (walk : (lift R).Walk S n x y) : (lift L).Walk S n x y := by
  induction walk with
  | here mem => exact .here mem
  | step mem edge _ ih =>
    obtain ⟨e, he, dir⟩ := edge
    exact .step mem ⟨e, sub he, dir⟩ ih

theorem lift_pack_mono {S : Finset (State V)} (sub : R ⊆ L) (pack : (lift L).Pack S s) :
    (lift R).Pack S s := by
  intro A good disj
  refine pack A (fun X hx ↦ ?_) disj
  obtain ⟨mem, stable, n, v, ne, k, le, walk⟩ := good X hx
  exact ⟨mem, stable, n, v, ne, k, le, lift_walk sub walk⟩

theorem Limited.reindex {w : I → V → ℤ} (lim : Limited w c) (e : J ↪ I) :
    Limited (w ∘ e) c := by
  classical
  intro A good disj
  have size : (A.image (Finset.map e)).card = A.card :=
    card_image_of_injective _ (Finset.map_injective e)
  rw [← size]
  apply lim
  · intro X hx
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hx
    refine ⟨(good Y hy).1.map, ?_⟩
    rw [sum_map]
    exact (good Y hy).2
  intro X hx Y hy ne
  obtain ⟨U, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨W, hw, rfl⟩ := mem_image.mp hy
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨u, uU, rfl⟩ := mem_map.mp hi
  obtain ⟨v, vW, eq⟩ := mem_map.mp hj
  exact disjoint_left.mp (disj _ hu _ hw (fun h ↦ ne (h ▸ rfl))) uU (e.injective eq ▸ vW)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Switching the mass-two pieces

The mass deficit bounds the total mass of all discarded pieces.
This bounds both the imbalance of the remaining darts and the cost
of restoring the discarded pieces after choosing the signs.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix

theorem abs_dot_le {V : Type} [Fintype V] {η : V → ℤ} (h : Signs η) (x : V → ℤ) :
    |η ⬝ᵥ x| ≤ mass x := by
  unfold dotProduct mass
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [abs_mul, h i, one_mul]

private theorem imbalance {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    {w : I → V → ℤ} (total : ∑ i, w i = 0) (A : Finset I) :
    mass (∑ i ∈ A, w i) ≤ ∑ i ∈ Aᶜ, mass (w i) := by
  have eq := eq_neg_of_add_eq_zero_left ((sum_add_sum_compl A w).trans total)
  rw [eq]
  unfold mass
  simp only [Pi.neg_apply, abs_neg, Finset.sum_apply]
  rw [sum_comm (s := Aᶜ)]
  exact sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _

theorem switchReduction :
    open scoped Classical in
    BalancedDeletion → SwitchPieces := by
  classical
  intro deletion s c
  obtain ⟨K, balance⟩ := deletion s (6*c+1) c (2*c) (by omega)
  refine ⟨K + 2*c, ?_⟩
  intro V I _ _ L pack w ok total lim
  have small (i) := (ok i).1
  obtain ⟨deficit, degree⟩ := pieceBound w c small total lim
  let A := univ.filter (fun i ↦ mass (w i) = 2)
  have cost : ∑ i ∈ Aᶜ, mass (w i) ≤ 2 * (c : ℤ) := by
    refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg
      (subset_univ Aᶜ) (fun i _ _ ↦ sub_nonneg.mpr (small i))).trans deficit)
    intro i hi
    have ne : mass (w i) ≠ 2 := by simpa [A] using hi
    have := small i
    omega
  choose f mem eq using fun i : A ↦ (ok i).2 (mem_filter.mp i.property).2
  have sub : Set.range f ⊆ L := by rintro _ ⟨i, rfl⟩; exact mem i
  have values : Values f = w ∘ Subtype.val := funext eq
  have deg : Degree f (6*c+1) := by
    intro v
    rw [values]
    change ∑ i : A, |w i.val v| ≤ _
    rw [sum_coe_sort A (fun i ↦ |w i v|)]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ ↦ abs_nonneg _)).trans ?_
    exact (degree v).trans (by omega)
  have limited : Limited (Values f) c := by
    rw [values]
    exact lim.reindex ⟨Subtype.val, Subtype.val_injective⟩
  have residual : mass (∑ i, Values f i) ≤ ((2*c : ℕ) : ℤ) := by
    rw [values]
    change mass (∑ i : A, w i.val) ≤ _
    rw [sum_coe_sort A w]
    exact (imbalance total A).trans (by simpa using cost)
  obtain ⟨η, signs, bound⟩ := balance f (lift_pack_mono sub pack) deg limited residual
  refine ⟨η, signs, ?_⟩
  rw [values] at bound
  change ∑ i : A, |η ⬝ᵥ w i.val| ≤ (K : ℤ) at bound
  rw [sum_coe_sort A (fun i ↦ |η ⬝ᵥ w i|)] at bound
  rw [← sum_add_sum_compl A, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact add_le_add bound ((sum_le_sum fun i _ ↦ abs_dot_le signs (w i)).trans cost)

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # One diagnostic word per private block with at most three ports -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

def OnSites {V : Type} (A : Finset V) (x : V → ℤ) : Prop := ∀ i, i ∉ A → x i = 0

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # One additional witness on at most three sites

A nonzero vector annihilated by a signing uses at least two sites.
Choose a witness using the possible third site whenever it occurs.
For any second signing, either the sum or the difference of the two
signings vanishes except at one site. Testing the two witnesses
therefore suffices to determine whether it vanishes on the block.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {A : Finset V} {σ η t w : V → ℤ} {W : Set (V → ℤ)}

private theorem one_site {u : V → ℤ} (small : A.card ≤ 1) (supp : OnSites A u)
    (total : ∑ i, u i = 0) (i : V) : u i = 0 := by
  by_cases hi : i ∈ A
  · rw [sum_eq_single_of_mem i (mem_univ _)] at total
    · exact total
    exact fun j _ ne ↦ supp j (fun hj ↦ ne (card_le_one.mp small j hj i hi))
  exact supp i hi

private theorem few_zeros (size : A.card ≤ 3) (signs : Signs σ)
    (supp : OnSites A t) (ne : t ≠ 0) (zero : σ ⬝ᵥ t = 0) :
    (A.filter fun i ↦ t i = 0).card ≤ 1 := by
  have count := card_filter_add_card_filter_not (s := A) (fun i ↦ t i = 0)
  by_contra! large
  have small : (A.filter fun i ↦ ¬ t i = 0).card ≤ 1 := by omega
  have outside : OnSites (A.filter fun i ↦ ¬ t i = 0) (fun i ↦ σ i * t i) := by
    intro i hi
    change σ i * t i = 0
    by_cases mem : i ∈ A
    · simp [mem] at hi
      rw [hi, mul_zero]
    rw [supp i mem, mul_zero]
  apply ne
  funext i
  exact (mul_eq_zero.mp (one_site small outside zero i)).resolve_left
    (abs_ne_zero.mp ((signs i).trans_ne one_ne_zero))

private theorem cover (size : A.card ≤ 3) (signs : Signs σ)
    (supp : ∀ x ∈ W, OnSites A x) (ht : t ∈ W) (ne : t ≠ 0) (zero : σ ⬝ᵥ t = 0) :
    ∃ w ∈ W, ∀ x ∈ W, ∀ i, t i = 0 → w i = 0 → x i = 0 := by
  have small := few_zeros size signs (supp _ ht) ne zero
  by_cases extra : ∃ w ∈ W, ∃ j, t j = 0 ∧ w j ≠ 0
  · obtain ⟨w, hw, j, tj, wj⟩ := extra
    refine ⟨w, hw, fun x hx i ti wi ↦ ?_⟩
    by_cases hi : i ∈ A
    · have hj : j ∈ A := by_contra fun miss ↦ wj (supp _ hw j miss)
      have eq := card_le_one.mp small i (mem_filter.mpr ⟨hi, ti⟩) j (mem_filter.mpr ⟨hj, tj⟩)
      exact (wj (eq ▸ wi)).elim
    exact supp _ hx i hi
  exact ⟨t, ht, fun x hx i ti _ ↦ by_contra fun nz ↦ extra ⟨x, hx, i, ti, nz⟩⟩

private theorem test {S : Finset V} {δ : V → ℤ} (small : S.card ≤ 1)
    (supp : ∀ x ∈ W, OnSites A x) (ht : t ∈ W) (hw : w ∈ W)
    (both : ∀ x ∈ W, ∀ i, t i = 0 → w i = 0 → x i = 0)
    (off : ∀ i ∈ A, i ∉ S → δ i = 0) (zt : δ ⬝ᵥ t = 0) (zw : δ ⬝ᵥ w = 0) :
    ∀ x ∈ W, δ ⬝ᵥ x = 0 := by
  have restricted (y) (hy : y ∈ W) : OnSites S (fun i ↦ δ i * y i) := by
    intro i hi
    change δ i * y i = 0
    by_cases mem : i ∈ A
    · rw [off i mem hi, zero_mul]
    rw [supp _ hy i mem, mul_zero]
  intro x hx
  apply sum_eq_zero
  intro i _
  by_cases hi : δ i = 0
  · exact mul_eq_zero_of_left hi _
  have tz := (mul_eq_zero.mp (one_site small (restricted t ht) zt i)).resolve_left hi
  have wz := (mul_eq_zero.mp (one_site small (restricted w hw) zw i)).resolve_left hi
  exact mul_eq_zero_of_right _ (both x hx i tz wz)

theorem blockWitness :
    ∀ {V : Type} [Fintype V] (A : Finset V), A.card ≤ 3 →
      ∀ σ : V → ℤ, Signs σ →
      ∀ W : Set (V → ℤ), (∀ x ∈ W, OnSites A x) →
      ∀ t ∈ W, ∃ w ∈ W, ∀ η : V → ℤ, Signs η →
        t ≠ 0 → σ ⬝ᵥ w = 0 → η ⬝ᵥ t = 0 → η ⬝ᵥ w = 0 → ∀ x ∈ W, η ⬝ᵥ x = 0 := by
  intro V _ A size σ signs W supp t ht
  by_cases zero : ∀ x ∈ W, σ ⬝ᵥ x = 0
  swap
  · push Not at zero
    obtain ⟨w, hw, nz⟩ := zero
    exact ⟨w, hw, fun _ _ _ eq ↦ (nz eq).elim⟩
  by_cases ne : t = 0
  · exact ⟨t, ht, fun _ _ nz ↦ (nz ne).elim⟩
  obtain ⟨w, hw, both⟩ := cover size signs supp ht ne (zero _ ht)
  refine ⟨w, hw, ?_⟩
  intro η unit _ sw et ew x hx
  have count := card_filter_add_card_filter_not (s := A) (fun i ↦ η i = σ i)
  by_cases small : (A.filter fun i ↦ η i = σ i).card ≤ 1
  · have off : ∀ i ∈ A, i ∉ A.filter (fun i ↦ η i = σ i) → (η + σ) i = 0 := by
      intro i hi miss
      simp [hi] at miss
      have a := (abs_eq (by decide)).mp (unit i)
      have b := (abs_eq (by decide)).mp (signs i)
      rw [Pi.add_apply]
      omega
    have eq := test small supp ht hw both off (by rw [add_dotProduct, et, zero _ ht, add_zero])
      (by rw [add_dotProduct, ew, sw, add_zero]) x hx
    rwa [add_dotProduct, zero _ hx, add_zero] at eq
  have few : (A.filter fun i ↦ ¬ η i = σ i).card ≤ 1 := by omega
  have off : ∀ i ∈ A, i ∉ A.filter (fun i ↦ ¬ η i = σ i) → (η - σ) i = 0 := by
    intro i hi miss
    simp [hi] at miss
    exact sub_eq_zero.mpr miss
  have eq := test few supp ht hw both off (by rw [sub_dotProduct, et, zero _ ht, sub_zero])
    (by rw [sub_dotProduct, ew, sw, sub_zero]) x hx
  rwa [sub_dotProduct, zero _ hx, sub_zero] at eq

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Private TU equations with signed exports on at most three sites -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

open Circuits

variable {N h r : ℕ} {I : Type}

def Part (π : Fin N → I) (b : I) (x : Fin N → ℤ) : Prop :=
  ∀ i, π i ≠ b → x i = 0

def portion (π : Fin N → I) (b : I) (x : Fin N → ℤ) (i : Fin N) : ℤ :=
  if π i = b then x i else 0

def Word (M : Matrix (Fin h) (Fin N) ℤ) (x : Fin N → ℤ) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∧ M *ᵥ x = 0

def Piece (M : Matrix (Fin h) (Fin N) ℤ) (x : Fin N → ℤ) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∧ Circuit (null M) x

def JointLimit (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (c : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] (x : J → Fin N → ℤ),
    (∀ j, Word M (x j) ∧ P *ᵥ x j = 0 ∧ x j ≠ 0) →
    (∀ i, ∑ j, x j i ≤ 1) → Fintype.card J ≤ c

/-- A native column is a singleton block with no private equations.
The ownership map partitions coordinates. The kernel condition states
block independence without prescribing an order on private rows. -/
structure Wings (I : Type) (M : Matrix (Fin h) (Fin N) ℤ)
    (P : Matrix (Fin r) (Fin N) ℤ) where
  owner : Fin N → I
  sites : I → Finset (Fin r)
  polarity : I → Fin r → ℤ
  links : Set (Dart (Fin r))
  tu : M.IsTotallyUnimodular
  privateRows : ∀ x : Fin N → ℤ, M *ᵥ x = 0 → ∀ b, M *ᵥ portion owner b x = 0
  arity : ∀ b, (sites b).card ≤ 3
  signs : ∀ b, Signs (polarity b)
  exports : ∀ b z, Circuit (null M) z → Part owner b z →
    OnSites (sites b) (P *ᵥ z) ∧ Allowed links (P *ᵥ z) ∧
      (mass (P *ᵥ z) = 2 → polarity b ⬝ᵥ (P *ᵥ z) = 0)

def WingSwitch : Prop :=
  ∀ s c : ℕ, ∃ K : ℕ, ∀ {N h r : ℕ} {I : Type} [Fintype I]
    (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P),
    (lift D.links).Pack univ s → M *ᵥ (1 : Fin N → ℤ) = 0 → P *ᵥ (1 : Fin N → ℤ) = 0 →
    JointLimit M P c → ∃ η : Fin r → ℤ, Signs η ∧ ∀ x, Word M x → η ⬝ᵥ (P *ᵥ x) ≤ (K : ℤ)

def WingPin : Prop :=
  ∀ s c : ℕ, ∃ k : ℕ, ∀ {N h r : ℕ} {I : Type} [Fintype I]
    (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P),
    (lift D.links).Pack univ s → M *ᵥ (1 : Fin N → ℤ) = 0 → P *ᵥ (1 : Fin N → ℤ) = 0 →
    JointLimit M P c → ∃ S : Finset (Fin N), S.card ≤ k ∧
      Cap.rho (Cap.rowSpace (Gain.restrictCols (univ \ S) M) ⊔
        Cap.rowSpace (Gain.restrictCols (univ \ S) P)) ≤ 1

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # Evaluating signed pairs in a two-sheet order

Choose each vertex sign so that its later state has value one.
A dart increasing in the order on both sheets then has nonpositive
signed value. Any positive value can be charged to a deleted endpoint.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

theorem sgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> decide

theorem dot_atom {V : Type} [Fintype V] (η : V → ℤ) (x : State V) :
    η ⬝ᵥ atom x = η x.1 * sgn x.2 := by
  simp [dotProduct, atom, mul_ite]

variable {I V : Type}

private def later (τ : State V → ℕ) (v : V) : ℤ :=
  if τ (v, false) < τ (v, true) then 1 else -1

private theorem unit_later (τ : State V → ℕ) : Signs (later τ) := by
  intro v
  unfold later
  split <;> decide

variable [Fintype V]

private theorem order_value {τ : State V → ℕ} (inj : Function.Injective τ) (x : State V) :
    later τ ⬝ᵥ atom x = if τ (mate x) < τ x then 1 else -1 := by
  obtain ⟨v, b⟩ := x
  have ne : τ (v, false) ≠ τ (v, true) := inj.ne (by simp)
  rw [dot_atom]
  cases b <;> simp [later, sgn, mate]
  split_ifs <;> omega

omit [Fintype V] in
private theorem incident (e : Dart V) {X : Finset V} (hit : e.tail.1 ∈ X ∨ e.head.1 ∈ X) :
    1 ≤ ∑ v ∈ X, |e.val v| := by
  have le (v) (hv : v ∈ X) : |e.val v| ≤ ∑ w ∈ X, |e.val w| :=
    single_le_sum (f := fun w ↦ |e.val w|) (fun _ _ ↦ abs_nonneg _) hv
  rcases hit with h | h
  · simpa [Dart.val, atom, e.diff, sgn_abs] using le _ h
  simpa [Dart.val, atom, Ne.symm e.diff, sgn_abs] using le _ h

theorem Ordered.charge {f : I → Dart V} {X : Finset V} (ord : Ordered f X) :
    ∃ η : V → ℤ, Signs η ∧ ∀ i, |η ⬝ᵥ Values f i| + η ⬝ᵥ Values f i ≤
      4 * ∑ v ∈ X, |Values f i v| := by
  obtain ⟨τ, inj, edge⟩ := ord
  refine ⟨later τ, unit_later τ, fun i ↦ ?_⟩
  let e := f i
  change |later τ ⬝ᵥ e.val| + later τ ⬝ᵥ e.val ≤ 4 * ∑ v ∈ X, |e.val v|
  have eq : later τ ⬝ᵥ e.val = (if τ (mate e.tail) < τ e.tail then 1 else -1) -
      (if τ (mate e.head) < τ e.head then 1 else -1) := by
    rw [Dart.val, dotProduct_sub, order_value inj, order_value inj]
  by_cases hit : e.tail.1 ∈ X ∨ e.head.1 ∈ X
  · have cost := incident e hit
    rw [eq]
    split_ifs <;> norm_num <;> omega
  obtain ⟨ht, hh⟩ := not_or.mp hit
  have up : τ e.tail < τ e.head := edge i _ _ (.inl ⟨rfl, rfl⟩) ht hh
  have down : τ (mate e.head) < τ (mate e.tail) := edge i _ _ (.inr ⟨rfl, rfl⟩) hh ht
  have nonpos : later τ ⬝ᵥ e.val ≤ 0 := by rw [eq]; split_ifs <;> omega
  rw [abs_of_nonpos nonpos, neg_add_cancel]
  exact mul_nonneg (by decide) (sum_nonneg (fun _ _ ↦ abs_nonneg _))

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Balancing ordered darts after bounded feedback deletion

Each deleted vertex contributes at most four times its degree.
The residual signed sum is bounded by the mass of the total vector.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix

theorem Signs.dot_le_mass {V : Type} [Fintype V] {η : V → ℤ} (signs : Signs η)
    (z : V → ℤ) : |η ⬝ᵥ z| ≤ mass z := by
  unfold dotProduct mass
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum (fun v _ ↦ by rw [abs_mul, signs v, one_mul])

theorem orderedBalance :
    open scoped Classical in
    ∀ {I V : Type} [Fintype I] [Fintype V] (f : I → Dart V) (d : ℕ), Degree f d →
      ∀ X : Finset V, Ordered f X → ∃ η : V → ℤ, Signs η ∧
        ∑ i, |η ⬝ᵥ Values f i| ≤ mass (∑ i, Values f i) + 4 * (d : ℤ) * X.card := by
  intro I V _ _ f d degree X ord
  obtain ⟨η, signs, charge⟩ := ord.charge
  refine ⟨η, signs, ?_⟩
  have cost : (∑ i, 4 * ∑ v ∈ X, |Values f i v|) ≤ 4 * (d : ℤ) * X.card := by
    rw [← mul_sum, sum_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by decide)
    have le := sum_le_sum (s := X) (fun v _ ↦ degree v)
    simpa [nsmul_eq_mul, mul_comm] using le
  have total := (sum_le_sum (s := univ) (fun i _ ↦ charge i)).trans cost
  rw [sum_add_distrib, ← dotProduct_sum] at total
  have lo := (abs_le.mp (signs.dot_le_mass (∑ i, Values f i))).1
  linarith

theorem feedbackReduction :
    open scoped Classical in
    PhysicalFeedback → BalancedDeletion := by
  intro feedback p d c b hd
  obtain ⟨k, bound⟩ := feedback p d c hd
  refine ⟨b + 4 * d * k, ?_⟩
  intro I V _ _ f pack degree limited small
  obtain ⟨X, size, ord⟩ := bound f pack degree limited
  obtain ⟨η, signs, le⟩ := orderedBalance f d degree X ord
  refine ⟨η, signs, le.trans ?_⟩
  push_cast
  exact add_le_add small (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr size) (by positivity))

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Adding coordinates of repeated columns

Summing along each fiber commutes with matrix evaluation and with
taking the portion owned by a given block. Empty fibers contribute zero.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow.WingCopies

open Finset Matrix
open scoped Classical

variable {I : Type} {N n h : ℕ} {π : Fin n → Fin N}

def merge {R : Type} [AddCommMonoid R] (π : Fin n → Fin N) (x : Fin n → R)
    (j : Fin N) : R := ∑ i, if π i = j then x i else 0

theorem reading {R : Type} [Semiring R] (A : Matrix (Fin h) (Fin N) R)
    (π : Fin n → Fin N) (x : Fin n → R) :
    A.submatrix id π *ᵥ x = A *ᵥ merge π x := by
  funext i
  simp only [mulVec, dotProduct, merge, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun j k ↦ A i j * (if π k = j then x k else 0))]
  simp [mul_ite]

theorem part {owner : Fin N → I} {b : I} {x : Fin n → ℤ}
    (hx : Part (owner ∘ π) b x) : Part owner b (merge π x) := by
  intro j hj
  apply sum_eq_zero
  intro i _
  split
  · next eq => exact hx i (by simp [eq, hj])
  · rfl

theorem portion_merge (owner : Fin N → I) (b : I) (π : Fin n → Fin N) (x : Fin n → ℤ) :
    merge π (portion (owner ∘ π) b x) = portion owner b (merge π x) := by
  funext j
  by_cases hj : owner j = b
  · rw [portion, ite_eq_left hj]
    apply sum_congr rfl
    intro i _
    by_cases eq : π i = j <;> simp [portion, eq, hj]
  rw [portion, ite_eq_right hj]
  apply sum_eq_zero
  intro i _
  by_cases eq : π i = j <;> simp [portion, eq, hj]

variable {z : Fin n → ℤ}

/-- Each nonzero merged entry has a nonzero contributing copy. -/
theorem source {j} (ne : merge π z j ≠ 0) : ∃ i, π i = j ∧ z i ≠ 0 := by
  by_contra! vanish
  apply ne
  apply sum_eq_zero
  intro i _
  by_cases eq : π i = j
  · simp [eq, vanish i eq]
  simp [eq]

/-- On an injectively labelled support, every active entry is unchanged. -/
theorem at_copy (inj : Set.InjOn π (Function.support z)) {i} (hi : z i ≠ 0) :
    merge π z (π i) = z i := by
  unfold merge
  rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left rfl]
  intro j _ ne
  by_cases hj : z j = 0
  · simp [hj]
  exact ite_eq_right (fun eq ↦ ne (inj hj hi eq))

end GroupOptimization.DeltaModularIP.Shared.Flow.WingCopies

/-! # Detecting charged blocks with a single private word -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix
open scoped Classical

variable {N h r : ℕ} {I : Type} {M : Matrix (Fin h) (Fin N) ℤ}
    {P : Matrix (Fin r) (Fin N) ℤ}

def Wings.value (D : Wings I M P) (b : I) (x : Fin N → ℤ) : Fin r → ℤ :=
  P *ᵥ portion D.owner b x

def Wings.cost [Fintype I] (D : Wings I M P) (x : Fin N → ℤ) (η : I → Fin r → ℤ) : ℤ :=
  ∑ b, |η b ⬝ᵥ D.value b x|

def Budget : Prop :=
  ∀ s c : ℕ, ∃ k : ℕ, ∀ {N h r : ℕ} {I : Type} [Fintype I]
    (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ) (D : Wings I M P),
    (lift D.links).Pack univ s → M *ᵥ (1 : Fin N → ℤ) = 0 → P *ᵥ (1 : Fin N → ℤ) = 0 →
    JointLimit M P c → ∀ x, Word M x →
    ∃ η : Fin r → ℤ, Signs η ∧
      D.cost x D.polarity + D.cost x (fun _ ↦ η) + D.cost 1 (fun _ ↦ η) ≤ (k : ℤ)

end GroupOptimization.DeltaModularIP.Shared.Flow

end

/-! # The signed flip cone detected by binary circulations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type}

def crosses (S : Finset V) (d : Dart V) : Prop := ¬ (d.tail.1 ∈ S ↔ d.head.1 ∈ S)

def inside (S : Finset V) (d : Dart V) : Prop := d.tail.1 ∈ S ∧ d.head.1 ∈ S

def bits (x : I → ℤ) : Prop := ∀ i, x i = 0 ∨ x i = 1

def within (z x : I → ℤ) : Prop := ∀ i, z i = 0 → x i = 0

variable [Fintype I]

def flux (f : I → Dart V) (z : I → ℤ) := ∑ i, z i • Values f i

def load (f : I → Dart V) (z : I → ℤ) (S : Finset V) :=
  ∑ i, if crosses S (f i) then z i else 0

structure Feasible (f : I → Dart V) (z : I → ℤ) : Prop where
  nonneg : ∀ i, 0 ≤ z i
  flow : flux f z = 0
  cut : ∀ S e, crosses S (f e) → 2 * z e ≤ load f z S

def localPrice (f : I → Dart V) (z c : I → ℤ) : Prop :=
  ∀ x, within z x → bits x → flux f x = 0 → 0 ≤ c ⬝ᵥ x

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Linearity of balances and support-restricted edge relations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

theorem flux_apply (f : I → Dart V) (z : I → ℤ) (v : V) :
    flux f z v = ∑ i, z i * Values f i v := by
  simp [flux, Finset.sum_apply]

theorem flux_add (f : I → Dart V) (x y : I → ℤ) :
    flux f (x+y) = flux f x + flux f y := by
  simp [flux, add_smul, sum_add_distrib]

theorem flux_sub (f : I → Dart V) (x y : I → ℤ) :
    flux f (x-y) = flux f x - flux f y := by
  simp [flux, sub_smul, sum_sub_distrib]

theorem flux_smul (f : I → Dart V) (r : ℤ) (x : I → ℤ) :
    flux f (r • x) = r • flux f x := by
  simp [flux, mul_smul, Finset.smul_sum]

theorem dot_flux [Fintype V] (f : I → Dart V) (z : I → ℤ) (p : V → ℤ) :
    p ⬝ᵥ flux f z = ∑ i, z i * (p ⬝ᵥ Values f i) := by
  simp only [flux, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem load_sub (f : I → Dart V) (x y : I → ℤ) (S : Finset V) :
    load f (x - y) S = load f x S - load f y S := by
  unfold load
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by split <;> simp

theorem load_smul (f : I → Dart V) (r : ℤ) (x : I → ℤ) (S : Finset V) :
    load f (r • x) S = r * load f x S := by
  simp [load, Finset.mul_sum, mul_ite]

omit [Fintype I] in
theorem within.trans {y : I → ℤ} (h : within z x) (h' : within x y) : within z y :=
  fun i hi ↦ h' i (h i hi)

omit [Fintype I] in
theorem within.sub {y : I → ℤ} (h : within z x) (h' : within z y) : within z (x-y) :=
  fun i hi ↦ by simp [h i hi,h' i hi]

omit [Fintype I] in
theorem within.smul (h : within z x) (r : ℤ) : within z (r • x) :=
  fun i hi ↦ by simp [h i hi]

theorem same_mate (u : State V) : atom (mate u) = -atom u := by
  obtain ⟨v,b⟩ := u
  funext i
  cases b <;> by_cases h : i = v <;> simp [atom, mate, sgn,h]

theorem on_single (f : I → Dart V) (e : I) :
    flux f (fun i ↦ if i = e then 1 else 0) = Values f e := by
  simp [flux, ite_smul]

omit [Fintype I] in
theorem within_single (h : 0 < z e) : within z (fun i ↦ if i = e then 1 else 0) := by
  intro i hi
  simp [show i ≠ e from fun eq ↦ by subst i; omega]

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Removing a positive edge leaves an integral return on its support -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

def reaches (f : I → Dart V) (z : I → ℤ) (e : I) (u : State V) :=
  ∃ t, within z t ∧ t e = 0 ∧ flux f t = atom (f e).tail - atom u

private theorem transport {u v : State V} (t : I → ℤ) (ht : within z t)
    (he : t e = 0) (h : flux f t = atom u - atom v) :
    reaches f z e u ↔ reaches f z e v := by
  constructor
  · rintro ⟨w, hw, ew, h'⟩
    refine ⟨w+t,fun i hi ↦ by simp [hw i hi,ht i hi],by simp [ew,he],?_⟩
    rw [flux_add, h', h]
    abel
  rintro ⟨w,hw,ew,h'⟩
  refine ⟨w-t,hw.sub ht,by simp [ew,he],?_⟩
  rw [flux_sub, h', h]
  abel

private theorem travel {i : I} (hi : 0 < z i) (ne : i ≠ e) :
    (reaches f z e (f i).tail ↔ reaches f z e (f i).head) ∧
    (reaches f z e (mate (f i).tail) ↔ reaches f z e (mate (f i).head)) := by
  refine ⟨transport _ (within_single hi) (by simp [ne.symm]) (on_single f i),?_⟩
  refine (transport _ (within_single hi) (by simp [ne.symm]) ?_).symm
  rw [on_single, same_mate, same_mate]
  unfold Values Dart.val
  abel

private def supports (R : State V → Prop) (v : V) := R (v,true) ∨ R (v,false)

private def dual (R : State V → Prop) (v : V) : ℤ :=
  (if R (v,true) then 1 else 0) - (if R (v,false) then 1 else 0)

private theorem supports_iff (R : State V → Prop) (u : State V) :
    supports R u.1 ↔ R u ∨ R (mate u) := by
  obtain ⟨v,b⟩ := u
  cases b <;> simp [supports,mate,or_comm]

variable [Fintype V]

private theorem dual_eval (R : State V → Prop) (u : State V) :
    dual R ⬝ᵥ atom u = (if R u then 1 else 0) - (if R (mate u) then 1 else 0) := by
  obtain ⟨v,b⟩ := u
  rw [dot_atom]
  cases b <;> simp [dual,mate,sgn]

private theorem dual_edge (ok : Feasible f z) (p : 0 < z e) :
    dual (reaches f z e) ⬝ᵥ Values f e = 0 := by
  let η := dual (reaches f z e)
  have eq := dot_flux f z η
  rw [ok.flow,dotProduct_zero,sum_eq_single e] at eq
  · exact (mul_eq_zero.mp eq.symm).resolve_left p.ne'
  · intro i _ ne
    rcases (ok.nonneg i).eq_or_lt with h | h
    · rw [← h,zero_mul]
    obtain ⟨u,v⟩ := travel (f := f) h ne
    simp [η, Values,Dart.val,dotProduct_sub,dual_eval,u,v]
  · simp

private theorem support_edge (ok : Feasible f z) (p : 0 < z e) :
    supports (reaches f z e) (f e).tail.1 ↔ supports (reaches f z e) (f e).head.1 := by
  let S := univ.filter (supports (reaches f z e))
  by_contra bad
  have cross : crosses S (f e) := by simpa [crosses,S] using bad
  have cut := ok.cut S e cross
  unfold load at cut
  rw [sum_eq_single e] at cut
  · simp [cross] at cut
    omega
  · intro i _ ne
    rcases (ok.nonneg i).eq_or_lt with h|h
    · simp [← h]
    obtain ⟨u,v⟩ := travel (f := f) h ne
    simp [crosses, S, supports_iff _ (f i).tail, supports_iff _ (f i).head,u,v]
  · simp

/-- A column can be generated integrally by the other columns in its
support. The cut inequalities rule out bridges. -/
theorem integralReturn :
    ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (z : I → ℤ),
      Feasible f z → ∀ e, 0 < z e → ∃ t, within z t ∧ flux f t = 0 ∧ t e = 1 := by
  intro V I _ _ f z ok e p
  have h := support_edge ok p
  have g := dual_edge ok p
  have start : reaches f z e (f e).tail := by
    exact ⟨0,fun _ _ ↦ rfl,rfl,by simp [flux]⟩
  rw [supports_iff _ (f e).tail, supports_iff _ (f e).head] at h
  have goal : reaches f z e (f e).head := by
    by_contra bad
    have back := (h.mp (Or.inl start)).resolve_left bad
    simp [Values,Dart.val,dotProduct_sub,dual_eval,start,bad,back] at g
    split at g <;> omega
  obtain ⟨t,sub,zero,eq⟩ := goal
  refine ⟨_,(within_single p).sub sub,?_,?_⟩
  · rw [flux_sub,on_single,eq]
    exact sub_self _
  · simp [zero]

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Row signing for balanced exports of mass at most two

Keep the assigned sign on odd rows and use zero on even rows.
Subtracting the original signing from twice this selection gives
another signing. On each export its dot product equals twice the
selected activity, which therefore has magnitude at most one.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Finset Matrix Binary.Glue Polyhedra Verifier

private theorem ternary {r : ℕ} {η u z : Fin r → ℤ} (signs : Signs ((2 : ℤ) • u - η))
    (zero : η ⬝ᵥ z = 0) (small : mass z ≤ 2) : Ternary (z ⬝ᵥ u) := by
  have le := (signs.dot_le_mass z).trans small
  rw [sub_dotProduct, smul_dotProduct, zero, sub_zero, smul_eq_mul, dotProduct_comm u z] at le
  rw [abs_le] at le
  unfold Ternary
  omega

theorem exportSigning :
    open scoped Classical in
    open Circuits Cap in
    ∀ {N h r : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin r) (Fin N) ℤ),
      SmallExports M P → DirectedExports M P → TUExports M P := by
  intro N h r M P small directed J _ f circuits
  obtain ⟨η, signs, zero⟩ := directed
  rw [tu_iff_rows]
  intro x
  let u (i) := (x i % 2) * η i
  have unit (i) : η i = 1 ∨ η i = -1 := (abs_eq (by decide)).mp (signs i)
  have doubled : Signs ((2 : ℤ) • u - η) := by
    intro i
    apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
    rcases unit i with eq | eq <;> simp [u, eq] <;> omega
  refine ⟨u, fun i ↦ matches_scale ?_ (unit i), ?_⟩
  · unfold Matches Ternary
    omega
  intro j
  exact ternary doubled (zero _ (circuits j)) (small _ (circuits j))

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # Pinning a functional bounded on kernel words

The signed-box residual agrees with the functional throughout the
integral kernel. Its total vanishes, so complementing a box point
bounds the negative residual as well. Pin both positive supports.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open GroupConstrainedIP Finset Matrix

theorem pinFunctional :
    open scoped Classical in
    open Circuits Cap in
    ∀ {N h : ℕ} (M : Matrix (Fin h) (Fin N) ℤ) (g : Fin N → ℤ) (k : ℕ),
      M.IsTotallyUnimodular → M *ᵥ (1 : Fin N → ℤ) = 0 → g ⬝ᵥ (1 : Fin N → ℤ) = 0 →
      (∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) → M *ᵥ x = 0 → g ⬝ᵥ x ≤ (k : ℤ)) →
        ∃ S : Finset (Fin N), S.card ≤ 2*k ∧ ∀ x : Fin N → ℤ, M *ᵥ x = 0 →
          (∀ i ∈ S, x i = 0) → g ⬝ᵥ x = 0 := by
  intro N h M g k tu ker total small
  have box (x : Fin N → ℤ) (hx : M *ᵥ x = 0) (inBox : Ports.Within x 1) :
      g ⬝ᵥ x ≤ (k : ℤ) := by
    apply small x _ hx
    intro i
    have hi : 0 ≤ x i ∧ x i ≤ 1 := by simpa using inBox i
    omega
  obtain ⟨u, agree, bound⟩ := Stages.residual tu box
  have sum_zero : u ⬝ᵥ 1 = 0 := (agree _ ker).symm.trans total
  have neg (x : Fin N → ℤ) (inBox : Ports.Within x 1) : (-u) ⬝ᵥ x ≤ (k : ℤ) := by
    have within : Ports.Within (1 - x) 1 := by
      intro i
      have hi : 0 ≤ x i ∧ x i ≤ 1 := by simpa using inBox i
      simpa using (show 0 ≤ 1 - x i ∧ 1 - x i ≤ 1 by omega)
    simpa [dotProduct_sub, sum_zero, neg_dotProduct] using bound _ within
  have pos_size : (Stages.positive 1 u).card ≤ k := by
    simpa [Stages.weight] using Stages.positive_le 1 u bound
  have neg_size : (Stages.positive 1 (-u)).card ≤ k := by
    simpa [Stages.weight] using Stages.positive_le 1 (-u) neg
  refine ⟨Stages.positive 1 u ∪ Stages.positive 1 (-u),
    (card_union_le _ _).trans ((Nat.add_le_add pos_size neg_size).trans_eq (two_mul k).symm), ?_⟩
  intro x hx pin
  rw [agree _ hx]
  apply sum_eq_zero
  intro i _
  rcases lt_trichotomy 0 (u i) with pos | eq | negative
  · rw [pin i (mem_union_left _ (by simp [Stages.positive, pos])), mul_zero]
  · rw [← eq, zero_mul]
  rw [pin i (mem_union_right _ (by simp [Stages.positive, negative])), mul_zero]

end GroupOptimization.DeltaModularIP.Shared.Flow

/-! # A tight cut in a signed circulation with negative cost -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type}

def confined (X : Finset V) (f : I → Dart V) (z : I → ℤ) :=
  ∀ i, z i ≠ 0 → inside X (f i)

def wide [Fintype V] (X S : Finset V) :=
  2 ≤ (X ∩ S).card ∧ 2 ≤ (X ∩ Sᶜ).card

def SmallerPrice (k : ℕ) : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (X : Finset V) (f : I → Dart V) (z c : I → ℤ),
    X.card < k → confined X f z → Feasible f z → localPrice f z c → 0 ≤ c ⬝ᵥ z

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Singleton cuts follow directly from vertex balance -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

omit [Fintype I] in
theorem at_vertex (d : Dart V) (v : V) :
    |d.val v| = if crosses {v} d then 1 else 0 := by
  have hd := d.diff
  by_cases a : v = d.tail.1
  · subst v
    simp [Dart.val,atom,crosses,hd,Ne.symm hd,sgn_abs]
  by_cases b : v = d.head.1
  · subst v
    simp [Dart.val,atom,crosses,hd,Ne.symm hd,sgn_abs]
  simp [Dart.val,atom,crosses,a,b,Ne.symm a,Ne.symm b]

theorem load_nonneg (h : ∀ i, 0 ≤ z i) (f : I → Dart V) (S : Finset V) :
    0 ≤ load f z S := sum_nonneg fun i _ ↦ by split; exact h _; exact le_rfl

theorem single_bound (h : ∀ i, 0 ≤ z i) (fl : flux f z = 0)
    {v : V} (hit : crosses {v} (f e)) : 2 * z e ≤ load f z {v} := by
  let w i := z i * Values f i v
  have ez : ∑ i, w i = 0 := by rw [← flux_apply,fl]; rfl
  have eq (i) : |w i| = if crosses {v} (f i) then z i else 0 := by
    simp [w,Values,abs_mul,abs_of_nonneg (h i),at_vertex,mul_ite]
  have sum : load f z {v} = ∑ i, |w i| := sum_congr rfl fun i _ ↦ (eq i).symm
  rw [sum, ← add_sum_erase _ _ (mem_univ e)]
  rw [← add_sum_erase _ _ (mem_univ e)] at ez
  have w0 : ∑ i ∈ univ.erase e, w i = -w e := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ez)
  have bound := abs_sum_le_sum_abs w (univ.erase e)
  rw [w0,abs_neg] at bound
  have ee := eq e
  rw [ite_eq_left hit] at ee
  omega

omit [Fintype I] in
theorem confined.restrict (hz : confined X f z) (h : within z x) : confined X f x :=
  fun i hi ↦ hz i fun he ↦ hi (h i he)

theorem small_side (hz : confined X f z) (h : ∀ i, 0 ≤ z i)
    (fl : flux f z = 0) (p : 0 < z e) (hit : crosses S (f e))
    (small : (X ∩ S).card ≤ 1) : 2 * z e ≤ load f z S := by
  obtain ⟨a,b⟩ := hz e p.ne'
  have meet : (X ∩ S).Nonempty := by
    by_cases u : (f e).tail.1 ∈ S
    · exact ⟨_,mem_inter.mpr ⟨a,u⟩⟩
    exact ⟨_, mem_inter.mpr ⟨b,by unfold crosses at hit; tauto⟩⟩
  obtain ⟨v,hv⟩ := meet
  have same (w) (hw : w ∈ X) : w ∈ S ↔ w ∈ ({v} : Finset V) := by
    rw [mem_singleton]
    exact ⟨fun h ↦ card_le_one.mp small w (mem_inter.mpr ⟨hw,h⟩) v hv,fun eq ↦ eq.symm ▸ (mem_inter.mp hv).2⟩
  have eq (i) (pos : z i ≠ 0) : crosses S (f i) ↔ crosses {v} (f i) := by
    obtain ⟨l,r⟩ := hz i pos
    rw [crosses,crosses,same _ l,same _ r]
  have sums : load f z S = load f z {v} := by
    apply sum_congr rfl
    intro i _
    by_cases t : z i = 0
    · simp [t]
    simp [eq i t]
  rw [sums]
  exact single_bound h fl ((eq e p.ne').mp hit)

variable [Fintype V]

theorem crosses_compl (S : Finset V) (d : Dart V) : crosses Sᶜ d ↔ crosses S d := by
  simp [crosses]
  tauto

theorem load_compl (S : Finset V) (f : I → Dart V) (z : I → ℤ) :
    load f z Sᶜ = load f z S := by simp [load,crosses_compl]

theorem of_wide (hz : confined X f z) (h : ∀ i, 0 ≤ z i) (fl : flux f z = 0)
    (big : ∀ S e, wide X S → crosses S (f e) → 0 < z e → 2 * z e ≤ load f z S) :
    Feasible f z := by
  refine ⟨h,fl,fun S e hit ↦ ?_⟩
  rcases (h e).eq_or_lt with p|p
  · simpa [← p] using load_nonneg h f S
  by_cases a : (X ∩ S).card ≤ 1
  · exact small_side hz h fl p hit a
  by_cases b : (X ∩ Sᶜ).card ≤ 1
  · rw [← load_compl]
    exact small_side hz h fl p ((crosses_compl _ _).mpr hit) b
  exact big S e ⟨by omega,by omega⟩ hit p

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Collapse the exterior to a single vertex with a prescribed heavy edge -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable {w : V}

def active (S : Finset V) (d : Dart V) := d.tail.1 ∈ S ∨ d.head.1 ∈ S

def slice (f : I → Dart V) (S : Finset V) (z : I → ℤ) : I → ℤ :=
  fun i ↦ if active S (f i) then z i else 0

def replace (f : I → Dart V) (e : I) (S : Finset V) (w : V) (hw : w ∉ S)
    (i : I) : Dart V :=
  if a : (f i).tail.1 ∈ S then
    if (f i).head.1 ∈ S then f i
    else ⟨(f i).tail, (w, !decide (i = e)), fun h ↦ hw ((show (f i).tail.1 = w from h) ▸ a)⟩
  else if b : (f i).head.1 ∈ S then
    ⟨(w, decide (i = e)), (f i).head, fun h ↦ hw ((show (f i).head.1 = w from h.symm) ▸ b)⟩
  else f i

omit [Fintype I] in
theorem crosses.active {d : Dart V} (h : crosses S d) : active S d := by
  unfold crosses at h
  unfold Cone.active
  tauto

omit [Fintype I] in
theorem slice_cross {i : I} (h : crosses S (f i)) (z : I → ℤ) :
    slice f S z i = z i := by simp [slice,h.active]

omit [Fintype I] in
theorem slice_nonzero {i : I} (h : slice f S z i ≠ 0) : active S (f i) ∧ z i ≠ 0 := by
  simpa [slice,ite_eq_right_iff] using h

omit [Fintype I] in
theorem end_in {i : I} (hw : w ∉ S) {v : V} (hv : v ∈ S) :
    Values (replace f e S w hw) i v = Values f i v := by
  have ne : v ≠ w := fun h ↦ hw (h ▸ hv)
  unfold Values replace
  split_ifs with a b d
  · rfl
  · have hn : v ≠ (f i).head.1 := fun h ↦ b (h ▸ hv)
    simp [Dart.val, atom, ne,hn]
  · have hn : v ≠ (f i).tail.1 := fun h ↦ a (h ▸ hv)
    simp [Dart.val, atom, ne,hn]
  · rfl

omit [Fintype I] in
theorem end_out {i : I} (hw : w ∉ S) {v : V} (hv : v ∉ S) (h : active S (f i)) :
    Values (replace f e S w hw) i v =
      if v = w ∧ crosses S (f i) then (if i = e then 1 else -1) else 0 := by
  have ne {u} (hu : u ∈ S) : v ≠ u := fun he ↦ hv (he.symm ▸ hu)
  unfold active at h
  by_cases a : (f i).tail.1 ∈ S
  · by_cases b : (f i).head.1 ∈ S
    · simp [Values,replace,a,b,Dart.val,atom,crosses,ne a,ne b]
    by_cases g : v = w <;> by_cases r : i = e <;>
      simp [Values,replace,a,b,Dart.val,atom,crosses,ne a,sgn,g,r] <;> grind
  have b := h.resolve_left a
  by_cases g : v = w <;> by_cases r : i = e <;>
    simp [Values,replace,a,b,Dart.val,atom,crosses,ne b,sgn,g,r] <;> grind

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Transport of balances and cut loads to a contracted shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable {w : V} (hw : w ∉ S)

omit [Fintype I] in
theorem vanish {i : I} (sub : within (slice f S z) x) (h : ¬active S (f i)) : x i = 0 :=
  sub i (by simp [slice,h])

theorem in_flux {v : V} (hv : v ∈ S) (e : I) (f : I → Dart V) (z : I → ℤ) :
    flux (replace f e S w hw) (slice f S z) v = flux f z v := by
  rw [flux_apply,flux_apply]
  apply sum_congr rfl
  intro i _
  rw [end_in hw hv]
  by_cases u : active S (f i)
  · simp [slice,u]
  have ne (t) (ht : t ∉ S) : v ≠ t := fun h ↦ ht (h ▸ hv)
  have a : (f i).tail.1 ∉ S := fun x ↦ u (.inl x)
  have b : (f i).head.1 ∉ S := fun x ↦ u (.inr x)
  simp [Values,Dart.val,atom,ne _ a,ne _ b]

theorem out_flux {v : V} (hv : v ∉ S) (sub : within (slice f S z) x)
    (hit : crosses S (f e)) :
    flux (replace f e S w hw) x v = if v = w then 2 * x e - load f x S else 0 := by
  rw [flux_apply]
  by_cases g : v = w
  · rw [ite_eq_left g]
    have two : 2 * x e = ∑ i, if i = e then 2 * x i else 0 := by simp
    rw [two,load,← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases a : active S (f i)
    · rw [end_out hw hv a]
      by_cases b : i = e
      · subst i
        simp [g,hit]
        ring
      simp [g,b]
      split <;> ring
    simp [vanish sub a]
  rw [ite_eq_right g]
  apply sum_eq_zero
  intro i _
  by_cases h : active S (f i)
  · simp [end_out hw hv h,g]
  simp [vanish sub h]

omit [Fintype I] in
theorem cross_replaced {i : I} {P : Finset V} (hp : w ∉ P) (a : active S (f i)) :
    crosses P (replace f e S w hw i) ↔ crosses (S ∩ P) (f i) := by
  by_cases t : (f i).tail.1 ∈ S
  · by_cases b : (f i).head.1 ∈ S <;> simp [crosses, replace,t,b,hp]
  have b := a.resolve_left t
  simp [crosses,replace,t,b,hp]

theorem load_slice {P : Finset V} (hp : w ∉ P) (e : I) (f : I → Dart V) (z : I → ℤ) :
    load (replace f e S w hw) (slice f S z) P = load f z (S ∩ P) := by
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases a : active S (f i)
  · simp [cross_replaced hw hp a,slice,a]
  have t : (f i).tail.1 ∉ S := fun x ↦ a (.inl x)
  have b : (f i).head.1 ∉ S := fun x ↦ a (.inr x)
  simp [slice,a,crosses,t,b]

variable [Fintype V]

theorem feasible_slice (ok : Feasible f z) (hit : crosses S (f e))
    (tight : 2 * z e = load f z S) :
    Feasible (replace f e S w hw) (slice f S z) := by
  have nn (i) : 0 ≤ slice f S z i := by unfold slice; split; exact ok.nonneg _; exact le_rfl
  have cut (P : Finset V) (i) (hp : w ∉ P) (hc : crosses P (replace f e S w hw i)) :
      2 * slice f S z i ≤ load (replace f e S w hw) (slice f S z) P := by
    rw [load_slice hw hp]
    by_cases h : active S (f i)
    · rw [slice,ite_eq_left h]
      exact ok.cut _ _ ((cross_replaced hw hp h).mp hc)
    simpa [slice,h] using load_nonneg ok.nonneg f (S ∩ P)
  refine ⟨nn,?_,?_⟩
  · funext v
    by_cases u : v ∈ S
    · rw [in_flux hw u,ok.flow]
    have eq : load f (slice f S z) S = load f z S := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases c : crosses S (f i)
      · rw [slice_cross c]
      simp [c]
    have sub : within (slice f S z) (slice f S z) := fun i h ↦ h
    rw [out_flux hw u sub hit,eq,slice_cross hit,tight,sub_self]
    simp
  intro P i hc
  by_cases a : w ∉ P
  · exact cut _ _ a hc
  rw [← load_compl]
  exact cut _ _ (by simpa using a) ((crosses_compl _ _).mpr hc)

omit [Fintype I] [Fintype V] in
theorem confined_slice (hz : confined X f z) (e : I) :
    confined (insert w (X ∩ S)) (replace f e S w hw) (slice f S z) := by
  intro i hi
  obtain ⟨a,p⟩ := slice_nonzero hi
  obtain ⟨l,r⟩ := hz _ p
  unfold active at a
  unfold inside replace
  split_ifs <;> simp_all

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # The two possible boundary patterns of a binary shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

structure Part (f : I → Dart V) (S : Finset V) (e : I) (z x : I → ℤ) : Prop where
  sub : within (slice f S z) x
  bit : bits x
  valid : ∀ v ∈ S, flux f x v = 0
  tight : 2 * x e = load f x S

theorem part {w : V} (hw : w ∉ S) (hit : crosses S (f e))
    (sub : within (slice f S z) x) (bit : bits x)
    (flow : flux (replace f e S w hw) x = 0) :
    Part f S e z x := by
  refine ⟨sub,bit,?_,?_⟩
  · intro v hv
    have eq := congrFun flow v
    rw [flux_apply] at eq ⊢
    refine Eq.trans (sum_congr rfl ?_) eq
    intro i _
    rw [end_in hw hv]
  have eq := congrFun flow w
  simpa [out_flux hw hw sub hit, sub_eq_zero] using eq

def light (f : I → Dart V) (S : Finset V) (e : I) :=
  (univ.erase e).filter fun i ↦ crosses S (f i)

theorem Part.count (hit : crosses S (f e)) (hx : Part f S e z x) :
    ∑ i ∈ light f S e, x i = x e := by
  have eq := hx.tight
  unfold load at eq
  rw [← add_sum_erase _ _ (mem_univ e),ite_eq_left hit] at eq
  rw [light,sum_filter]
  omega

theorem Part.pattern (hit : crosses S (f e)) (hx : Part f S e z x) :
    (∀ i, crosses S (f i) → x i = 0) ∨
    ∃ k ∈ light f S e, x e = 1 ∧ (∀ i ∈ light f S e, x i = if i = k then 1 else 0) := by
  let t := (light f S e).filter fun i ↦ x i = 1
  have size : (t.card : ℤ) = x e := by
    calc
      _ = ∑ i ∈ t, (1:ℤ) := by simp
      _ = ∑ i ∈ light f S e, x i := by
          unfold t
          rw [sum_filter]
          exact sum_congr rfl (fun i _ ↦ by rcases hx.bit i with h|h <;> simp [h])
      _ = _ := hx.count hit
  rcases hx.bit e with u|u
  · left
    intro i hi
    by_cases a : i = e
    · rw [a,u]
    rcases hx.bit i with h|h
    · exact h
    have mem : i ∈ t := by simp [t,light,a,hi,h]
    have := card_pos.mpr ⟨_,mem⟩
    omega
  obtain ⟨k,hk⟩ := card_eq_one.mp (show t.card = 1 by omega)
  have mem (i) : i ∈ light f S e ∧ x i = 1 ↔ i = k := by
    have h : i ∈ t ↔ i = k := by rw [hk,mem_singleton]
    exact mem_filter.symm.trans h
  refine .inr ⟨k,((mem k).mpr rfl).1,u,?_⟩
  intro i hi
  split
  · next h => exact ((mem i).mpr h).2
  · next h => exact (hx.bit i).resolve_right fun b ↦ h ((mem i).mp ⟨hi,b⟩)

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Moving integral circulations up to the first tight inequality -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

theorem first_boundary {J : Type} [Fintype J] (a b : J → ℤ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, a i = 0 → b i = 0) (pos : ∃ i, 0 < b i) :
    ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ (∀ i, t * b i ≤ r * a i) ∧
      ∃ j, 0 < a j ∧ t * b j = r * a j := by
  let U := univ.filter (fun i ↦ 0 < b i)
  have h : U.Nonempty := by
    obtain ⟨i,hi⟩ := pos
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,least⟩ := U.exists_min_image (fun i ↦ (a i : ℚ) / b i) h
  have pk := (mem_filter.mp hk).2
  have ak : 0 < a k := lt_of_le_of_ne (ha k) (fun e ↦ pk.ne' (hb k e.symm))
  refine ⟨b k,a k,pk,ak,?_,k,ak,mul_comm _ _⟩
  intro i
  by_cases p : 0 < b i
  · have bound := (div_le_div_iff₀ (show (0:ℚ) < b k by exact_mod_cast pk)
      (show (0:ℚ) < b i by exact_mod_cast p)).mp (least i (mem_filter.mpr ⟨mem_univ _,p⟩))
    rw [mul_comm (b k)]
    exact_mod_cast bound
  exact (mul_nonpos_of_nonneg_of_nonpos ak.le (not_lt.mp p)).trans (mul_nonneg pk.le (ha i))

variable [Fintype V]

def test (X : Finset V) (f : I → Dart V) (z : I → ℤ) (x : I → ℤ) :
    I ⊕ Finset V × I → ℤ
  | .inl i => x i
  | .inr (S,i) =>
    if wide X S ∧ crosses S (f i) ∧ 0 < z i then load f x S - 2 * x i else 0

theorem test_step (r t : ℤ) (j : I ⊕ Finset V × I) :
    test X f z (r • z - t • x) j = r * test X f z z j - t * test X f z x j := by
  rcases j with i|⟨S,i⟩
  · simp [test]
  by_cases h : wide X S ∧ crosses S (f i) ∧ 0 < z i
  · simp only [test,ite_eq_left h,load_sub,load_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp [test,h]

theorem test_ok (pos : ∀ i, 0 ≤ z i) (hz : confined X f z) (hw : within z x) (flow : flux f x = 0)
    (nn : ∀ j, 0 ≤ test X f z x j) : Feasible f x := by
  have h : ∀ i, 0 ≤ x i := fun i ↦ nn (.inl i)
  refine of_wide (hz.restrict hw) h flow ?_
  intro S i hs hc hp
  have p : 0 < z i := by
    have := pos i
    have ne : z i ≠ 0 := fun he ↦ hp.ne' (hw i he)
    omega
  have := nn (.inr (S,i))
  exact sub_nonneg.mp (by simpa [test,hs,hc,p] using this)

theorem push (hz : confined X f z) (ok : Feasible f z)
    (thin : ∀ S i, wide X S → crosses S (f i) → 0 < z i → 2 * z i < load f z S)
    (cheap : c ⬝ᵥ z < 0) (hw : within z x) (flow : flux f x = 0)
    (free : c ⬝ᵥ x = 0) (ex : ∃ i, 0 < x i) :
    ∃ y, within z y ∧ Feasible f y ∧ c ⬝ᵥ y < 0 ∧
      ((∃ i, 0 < z i ∧ y i = 0) ∨ ∃ S i, wide X S ∧ crosses S (f i) ∧
        0 < y i ∧ 2 * y i = load f y S) := by
  have nn : ∀ j, 0 ≤ test X f z z j := by
    rintro (i|⟨S,i⟩)
    · exact ok.nonneg _
    simp only [test]
    split
    · next h => exact sub_nonneg.mpr (ok.cut _ _ h.2.1)
    · exact le_rfl
  have same : ∀ j, test X f z z j = 0 → test X f z x j = 0 := by
    rintro (i|⟨S,i⟩)
    · exact hw _
    simp only [test]
    split
    · next h =>
        have := thin S i h.1 h.2.1 h.2.2
        omega
    · exact id
  obtain ⟨v,hv⟩ := ex
  obtain ⟨r,t,pr,pt,le,j,hj,eq⟩ := first_boundary _ _ nn same ⟨.inl v,hv⟩
  let y := r • z - t • x
  have sub := (within.smul (z := z) (x := z) (fun _ h ↦ h) r).sub (hw.smul t)
  have flow' : flux f y = 0 := by
    rw [show y = _ from rfl,flux_sub,flux_smul,flux_smul,ok.flow,flow,smul_zero,smul_zero,sub_zero]
  have pos : Feasible f y := test_ok (ok.nonneg) hz sub flow' (fun i ↦ by
    rw [test_step]
    exact sub_nonneg.mpr (le i))
  refine ⟨y,sub,pos,?_,?_⟩
  · unfold y
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,free,smul_zero,sub_zero,smul_eq_mul]
    exact mul_neg_of_pos_of_neg pr cheap
  have hit : test X f z y j = 0 := by rw [test_step,eq,sub_self]
  rcases j with i|⟨S,i⟩
  · exact .inl ⟨i,hj,hit⟩
  simp only [test] at hj hit
  by_cases h : wide X S ∧ crosses S (f i) ∧ 0 < z i
  · rw [ite_eq_left h] at hit
    ·
      rcases (pos.nonneg i).eq_or_lt with w|w
      · exact .inl ⟨i,h.2.2,w.symm⟩
      exact .inr ⟨S,i,h.1,h.2.1,w,(sub_eq_zero.mp hit).symm⟩
  · simp [h] at hj

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Gluing shore solutions that agree on the cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable [Fintype V] {y : I → ℤ}

def joint (f : I → Dart V) (S : Finset V) (x y : I → ℤ) :=
  fun i ↦ if active S (f i) then x i else y i

def owner (f : I → Dart V) (S : Finset V) (c : I → ℤ) :=
  fun i ↦ if active S (f i) then c i else 0

omit [Fintype V] in
theorem joint_cost (f : I → Dart V) (S : Finset V) (x y c : I → ℤ) :
    c ⬝ᵥ joint f S x y = owner f S c ⬝ᵥ x + (c - owner f S c) ⬝ᵥ y := by
  unfold dotProduct
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by by_cases h : active S (f i) <;> simp [joint,owner,h]

omit [Fintype I] in
theorem used_both (d : Dart V) : active S d ∧ active Sᶜ d ↔ crosses S d := by
  simp [active,crosses]
  tauto

omit [Fintype I] in
theorem active_either (d : Dart V) : active S d ∨ active Sᶜ d := by
  simp [active]
  tauto

omit [Fintype I] in
theorem joint_slice (f : I → Dart V) (S : Finset V) (z : I → ℤ) :
    joint f S (slice f S z) (slice f Sᶜ z) = z := by
  funext i
  by_cases h : active S (f i)
  · simp [joint,slice,h]
  simp [joint,slice,h,(active_either _).resolve_left h]

omit [Fintype V] in
theorem flux_agree {v : V} (hv : v ∈ S)
    (eq : ∀ i, active S (f i) → x i = y i) : flux f x v = flux f y v := by
  rw [flux_apply,flux_apply]
  apply sum_congr rfl
  intro i _
  by_cases a : active S (f i)
  · rw [eq i a]
  have h : v ≠ (f i).tail.1 := fun h ↦ a (.inl (h ▸ hv))
  have g : v ≠ (f i).head.1 := fun h ↦ a (.inr (h ▸ hv))
  simp [Values,Dart.val,atom,h,g]

theorem joint_nonneg (hx : Part f S e z x) (hy : Part f Sᶜ e z y)
    (same : ∀ i, crosses S (f i) → x i = y i) (loc : localPrice f z c) :
    0 ≤ owner f S c ⬝ᵥ x + (c - owner f S c) ⬝ᵥ y := by
  rw [← joint_cost]
  apply loc
  · intro i hi
    simp [joint,hx.sub i (by simp [slice,hi]),hy.sub i (by simp [slice,hi])]
  · intro i
    unfold joint
    split
    · exact hx.bit _
    exact hy.bit _
  funext v
  by_cases hv : v ∈ S
  · refine (flux_agree (f := f) hv ?_).trans (hx.valid v hv)
    intro i hi
    simp [joint,hi]
  have hh := mem_compl.mpr hv
  refine (flux_agree (f := f) hh ?_).trans (hy.valid v hh)
  intro i hi
  exact ite_eq_right_iff.mpr fun h ↦ same i ((used_both _).mp ⟨h,hi⟩)

omit [Fintype V] in
theorem blank (f : I → Dart V) (S : Finset V) (e : I) (z : I → ℤ) : Part f S e z 0 :=
  ⟨fun _ _ ↦ rfl,fun _ ↦ Or.inl rfl,fun _ _ ↦ by simp [flux],by simp [load]⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # A minimum-support obstruction forces a tight cut -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

theorem choose_direction [Fintype V] (ok : Feasible f z) (loc : localPrice f z c)
    (neg : c ⬝ᵥ z < 0) :
    ∃ x, within z x ∧ flux f x = 0 ∧ c ⬝ᵥ x = 0 ∧ ∃ i, 0 < x i := by
  have nonzero : ∃ j, 0 < z j := by
    by_contra! no
    have hz : z = 0 := funext fun i ↦ le_antisymm (no i) (ok.nonneg i)
    simp [hz] at neg
  obtain ⟨j,hj⟩ := nonzero
  obtain ⟨e,_,top⟩ := univ.exists_max_image z ⟨j,mem_univ j⟩
  have p : 0 < z e := hj.trans_le (top j (mem_univ j))
  have diff : ∃ i, 0 < z i ∧ z i < z e := by
    by_contra! same
    let u := fun i ↦ if z i = 0 then (0:ℤ) else 1
    have eq : z = z e • u := by
      funext i
      rcases (ok.nonneg i).eq_or_lt with a|a
      · simp [u,← a]
      simp [u,(top i (mem_univ _)).antisymm (same i a),p.ne']
    have flow : flux f u = 0 := by
      have zero := ok.flow
      nth_rw 1 [eq] at zero
      rw [flux_smul] at zero
      funext i
      have hv := congrFun zero i
      simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hv
      exact (mul_eq_zero.mp hv).resolve_left p.ne'
    have hu := loc u (fun i hi ↦ by simp [u,hi]) (fun i ↦ by unfold u; split <;> simp) flow
    nth_rw 1 [eq] at neg
    rw [dotProduct_smul,smul_eq_mul] at neg
    exact neg.not_ge (mul_nonneg p.le hu)
  obtain ⟨i,hi,low⟩ := diff
  obtain ⟨t,sub,bal,te⟩ := integralReturn f z ok e p
  let x := (c ⬝ᵥ t) • z - (c ⬝ᵥ z) • t
  have support := (within.smul (z := z) (x := z) (fun _ h ↦ h) (c ⬝ᵥ t)).sub (sub.smul (c ⬝ᵥ z))
  have flow : flux f x = 0 := by
    unfold x
    rw [flux_sub,flux_smul,flux_smul,ok.flow,bal,smul_zero,smul_zero,sub_zero]
  have free : c ⬝ᵥ x = 0 := by
    unfold x
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have nz : ∃ j, x j ≠ 0 := by
    by_contra! bad
    have a := bad e
    have b := bad i
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, te, mul_one, sub_eq_zero] at a b
    have ne : c ⬝ᵥ t ≠ 0 := by intro h; rw [h,zero_mul] at a; omega
    rw [← a,mul_assoc] at b
    have h := mul_left_cancel₀ ne b
    rcases le_or_gt (t i) 0 with u|u
    · exact hi.not_ge (h.le.trans (mul_nonpos_of_nonneg_of_nonpos p.le u))
    exact low.not_ge ((le_mul_of_one_le_right p.le (show 1 ≤ t i by omega)).trans h.ge)
  obtain ⟨k,hk⟩ := nz
  rcases hk.lt_or_gt with q|q
  · refine ⟨(-1:ℤ) • x,support.smul _,?_,?_,k,?_⟩
    · rw [flux_smul,flow,smul_zero]
    · rw [dotProduct_smul,free,smul_zero]
    · simp [q]
  exact ⟨x,support,flow,free,k,q⟩

theorem localPrice.restrict (h : localPrice f z c) (sub : within z x) : localPrice f x c :=
  fun t ht ↦ h t (sub.trans ht)

def live (z : I → ℤ) := univ.filter (fun i ↦ z i ≠ 0)

theorem narrowPrice :
    ∀ {V I : Type} [Fintype V] [Fintype I] (X : Finset V) (f : I → Dart V) (z c : I → ℤ),
      confined X f z → Feasible f z → localPrice f z c →
      (∀ y, within z y → Feasible f y → ∀ S e, wide X S → crosses S (f e) →
        0 < y e → 2 * y e = load f y S → 0 ≤ c ⬝ᵥ y) → 0 ≤ c ⬝ᵥ z := by
  intro V I _ _ X f z c
  induction z using WellFounded.induction
      (measure (fun z : I → ℤ ↦ (live z).card)).wf with
  | h z ih =>
    intro hz ok loc bound
    by_contra! neg
    have thin : ∀ S i, wide X S → crosses S (f i) → 0 < z i → 2*z i < load f z S := by
      intro S i wide hit p
      exact lt_of_le_of_ne (ok.cut _ _ hit) (fun eq ↦ neg.not_ge
        (bound z (fun _ h ↦ h) ok S i wide hit p eq))
    obtain ⟨x,hw,flow,free,ex⟩ := choose_direction ok loc neg
    obtain ⟨y,sub,hy,cost,hit⟩ := push hz ok thin neg hw flow free ex
    apply cost.not_ge
    rcases hit with ⟨i,hz,hi⟩|⟨S,i,wide,cross,p,eq⟩
    · have lt : live y ⊂ live z := by
        simp only [live,Finset.ssubset_def]
        refine ⟨fun j hj ↦ mem_filter.mpr ⟨mem_univ _,fun he ↦
          (mem_filter.mp hj).2 (sub j he)⟩,fun h ↦ ?_⟩
        exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ i,hz.ne'⟩))).2 hi
      exact ih y (card_lt_card lt) (confined.restrict ‹confined X f z› sub) hy (loc.restrict sub)
        (fun x hw ↦ bound x (sub.trans hw))
    exact bound y sub hy S i wide cross p eq

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # One shared integer price for each possible second crossing -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

def Shape (f : I → Dart V) (S : Finset V) (e i : I) (x : I → ℤ) :=
  x e = 1 ∧ ∀ j ∈ light f S e, x j = if j = i then 1 else 0

theorem least (P : (I → ℤ) → Prop) (h : ∃ u, bits u ∧ P u) (c : I → ℤ) :
    ∃ u, bits u ∧ P u ∧ ∀ v, bits v → P v → c ⬝ᵥ u ≤ c ⬝ᵥ v := by
  let A := univ.image (fun U : Finset I ↦ fun i ↦ if i ∈ U then (1:ℤ) else 0)
  have mem (v : I → ℤ) : v ∈ A ↔ bits v := by
    constructor
    · intro hv
      obtain ⟨U,_,rfl⟩ := mem_image.mp hv
      intro i
      by_cases hi : i ∈ U <;> simp [hi]
    intro b
    refine mem_image.mpr ⟨univ.filter (fun i ↦ v i = 1),mem_univ _,?_⟩
    funext i
    rcases b i with h|h <;> simp [h]
  obtain ⟨u,b,a⟩ := h
  obtain ⟨x,hx,lo⟩ := (A.filter P).exists_min_image (fun v ↦ c ⬝ᵥ v)
    ⟨u,mem_filter.mpr ⟨(mem u).mpr b,a⟩⟩
  exact ⟨x,(mem x).mp (mem_filter.mp hx).1,(mem_filter.mp hx).2,fun v bv pv ↦
    lo v (mem_filter.mpr ⟨(mem v).mpr bv,pv⟩)⟩

theorem credit (P Q : (I → ℤ) → Prop) (a b : I → ℤ)
    (h : ∀ x y, bits x → P x → bits y → Q y → 0 ≤ a ⬝ᵥ x + b ⬝ᵥ y) :
    ∃ t : ℤ, (∀ x, bits x → P x → t ≤ a ⬝ᵥ x) ∧ (∀ y, bits y → Q y → -t ≤ b ⬝ᵥ y) := by
  by_cases f : ∃ x, bits x ∧ P x
  · obtain ⟨x,bx,px,lo⟩ := least P f a
    exact ⟨_,lo,fun y by' qy ↦ by have := h x y bx px by' qy; omega⟩
  have none (x) (hx : bits x) (p : P x) : False := f ⟨_,hx,p⟩
  by_cases g : ∃ y, bits y ∧ Q y
  · obtain ⟨y,_,_,lo⟩ := least Q g b
    exact ⟨-(b ⬝ᵥ y),fun x hx p ↦ (none x hx p).elim,by simpa⟩
  exact ⟨0,fun x hx p ↦ (none x hx p).elim,fun y hy q ↦ (g ⟨_,hy,q⟩).elim⟩

variable [Fintype V]

theorem light_compl (f : I → Dart V) (S : Finset V) (e : I) :
    light f Sᶜ e = light f S e := by simp [light,crosses_compl]

theorem credits (loc : localPrice f z c) (S : Finset V) (e : I) :
    ∃ t : I → ℤ, (∀ i x, Part f S e z x → Shape f S e i x → t i ≤ owner f S c ⬝ᵥ x) ∧
      (∀ i y, Part f Sᶜ e z y → Shape f Sᶜ e i y → -(t i) ≤ (c-owner f S c) ⬝ᵥ y) := by
  have h (i) := credit (fun x ↦ Part f S e z x ∧ Shape f S e i x)
    (fun y ↦ Part f Sᶜ e z y ∧ Shape f Sᶜ e i y) (owner f S c) (c-owner f S c)
  have go (i) : ∃ t : ℤ, (∀ x, Part f S e z x → Shape f S e i x → t ≤ owner f S c ⬝ᵥ x) ∧
      (∀ y, Part f Sᶜ e z y → Shape f Sᶜ e i y → -t ≤ (c-owner f S c) ⬝ᵥ y) := by
    obtain ⟨t,l,r⟩ := h i (by
      rintro x y _ ⟨hx,ex,px⟩ _ ⟨hy,ey,py⟩
      rw [light_compl] at py
      refine joint_nonneg hx hy ?_ loc
      intro j hj
      by_cases a : j = e
      · rw [a,ex,ey]
      have hj' : j ∈ light f S e := by simp [light,a,hj]
      rw [px j hj',py j hj'])
    exact ⟨t,fun x hx p ↦ l x hx.bit ⟨hx,p⟩,fun y hy p ↦ r y hy.bit ⟨hy,p⟩⟩
  choose t l r using go
  exact ⟨t,l,r⟩

def pay (f : I → Dart V) (S : Finset V) (e : I) (t : I → ℤ) :=
  fun i ↦ if i ∈ light f S e then t i else 0

theorem pay_compl (f : I → Dart V) (S : Finset V) (e : I) (t : I → ℤ) :
    pay f Sᶜ e (-t) = -pay f S e t := by
  funext i
  by_cases h : i ∈ light f S e <;> simp [pay,light_compl,h]

omit [Fintype V] in
theorem pay_cost (f : I → Dart V) (S : Finset V) (e : I) (t x : I → ℤ) :
    pay f S e t ⬝ᵥ x = ∑ i ∈ light f S e, t i * x i := by
  simp [pay,dotProduct,ite_mul]

omit [Fintype V] in
theorem shifted {t : I → ℤ} (hit : crosses S (f e))
    (left : ∀ i x, Part f S e z x → Shape f S e i x → t i ≤ c ⬝ᵥ x)
    (nil : ∀ x, Part f S e z x → (∀ i, crosses S (f i) → x i = 0) → 0 ≤ c ⬝ᵥ x)
    (hx : Part f S e z x) : 0 ≤ (c - pay f S e t) ⬝ᵥ x := by
  rw [sub_dotProduct,pay_cost,sub_nonneg]
  rcases hx.pattern hit with h|⟨i,hi,u,b⟩
  · rw [sum_eq_zero (fun j hj ↦ by rw [h j (mem_filter.mp hj).2,mul_zero])]
    exact nil x hx h
  rw [sum_eq_single_of_mem i hi (fun j hj ne ↦ by rw [b j hj,ite_eq_right ne,mul_zero]),
    b i hi,ite_eq_left rfl,mul_one]
  exact left i x hx ⟨u,b⟩

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # The signed cut cone and binary pricing agree -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable [Fintype V]

theorem side_price (ind : SmallerPrice X.card) (hz : confined X f z)
    (ok : Feasible f z) (hs : wide X S) (hit : crosses S (f e))
    (tight : 2 * z e = load f z S)
    (price : ∀ x, Part f S e z x → 0 ≤ c ⬝ᵥ x) : 0 ≤ c ⬝ᵥ slice f S z := by
  have gap := hs.2
  obtain ⟨w,h⟩ := card_pos.mp (show 0 < (X ∩ Sᶜ).card by omega)
  have hw : w ∉ S := mem_compl.mp (mem_inter.mp h).2
  refine ind _ _ _ _ ?_ (confined_slice hw hz e) (feasible_slice hw ok hit tight)
    (fun x sub b flow ↦ price x (part hw hit sub b flow))
  have total : (X ∩ S).card + (X ∩ Sᶜ).card = X.card := by
    rw [← card_union_of_disjoint (by simp [disjoint_left]; exact fun _ _ h _ ↦ h)]
    congr 1
    ext
    simp
  have bound := card_insert_le w (X ∩ S)
  omega

theorem pay_slice (f : I → Dart V) (S : Finset V) (e : I) (t z : I → ℤ) :
    pay f S e t ⬝ᵥ slice f S z = pay f S e t ⬝ᵥ slice f Sᶜ z := by
  rw [pay_cost,pay_cost]
  apply sum_congr rfl
  intro i hi
  have cross := (mem_filter.mp hi).2
  rw [slice_cross cross,slice_cross ((crosses_compl _ _).mpr cross)]

theorem contractPrice :
    ∀ {V I : Type} [Fintype V] [Fintype I] (X : Finset V) (f : I → Dart V) (z c : I → ℤ),
      SmallerPrice X.card → confined X f z → Feasible f z → localPrice f z c →
      ∀ S e, wide X S → crosses S (f e) → 0 < z e → 2 * z e = load f z S → 0 ≤ c ⬝ᵥ z := by
  intro V I _ _ X f z c ind hz ok loc S e wide hit _ tight
  obtain ⟨t,left,right⟩ := credits loc S e
  have l := side_price ind hz ok wide hit tight (c := owner f S c - pay f S e t)
    (fun _ hx ↦ shifted hit left (fun x ha no ↦ by
      simpa using joint_nonneg ha (blank f Sᶜ e z) (fun i hi ↦ no i hi) loc) hx)
  have wide' : Cone.wide X Sᶜ := ⟨wide.2,by simpa using wide.1⟩
  have hit' := (crosses_compl _ _).mpr hit
  have tight' : 2 * z e = load f z Sᶜ := by rw [load_compl,tight]
  have r := side_price ind hz ok wide' hit' tight'
    (c := (c-owner f S c) - pay f Sᶜ e (-t))
    (fun _ hy ↦ shifted (t := -t) hit' right (fun y hb no ↦ by
      simpa using joint_nonneg (blank f S e z) hb
        (fun i hi ↦ (no i ((crosses_compl _ _).mpr hi)).symm) loc) hy)
  rw [pay_compl,sub_neg_eq_add,add_dotProduct] at r
  rw [sub_dotProduct,pay_slice] at l
  have eq := joint_cost f S (slice f S z) (slice f Sᶜ z) c
  rw [joint_slice] at eq
  omega

theorem cutCone :
    ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (z c : I → ℤ),
      Feasible f z → localPrice f z c → 0 ≤ c ⬝ᵥ z := by
  have induction (k : ℕ) : SmallerPrice k := by
    induction k with
    | zero =>
        intro V I _ _ X f z c h
        omega
    | succ k ih =>
        intro V I _ _ X f z c lt hz ok loc
        refine narrowPrice X f z c hz ok loc ?_
        intro y sub hy S e wide hit p tight
        have step : SmallerPrice X.card := by
          intro V I _ _ U f z c small
          exact ih U f z c (by omega)
        exact contractPrice X f y c step (hz.restrict sub) hy (loc.restrict sub) S e wide hit p tight
  intro V I _ _ f z c ok loc
  exact induction (Fintype.card V+1) univ f z c (by simp)
    (fun _ _ ↦ ⟨mem_univ _,mem_univ _⟩) ok loc

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # A binary circulation crosses each cut evenly -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

variable [Fintype V]

theorem edge_even (S : Finset V) (d : Dart V) :
    (2:ℤ) ∣ (if crosses S d then 1 else 0) -
      (fun v ↦ if v ∈ S then (1:ℤ) else 0) ⬝ᵥ d.val := by
  obtain ⟨⟨u,a⟩,⟨v,b⟩,ne⟩ := d
  rw [Dart.val,dotProduct_sub,dot_atom,dot_atom]
  by_cases t : u ∈ S <;> by_cases h : v ∈ S <;> cases a <;> cases b <;>
    simp [crosses,sgn,t,h]

theorem load_even (h : flux f z = 0) (S : Finset V) : (2:ℤ) ∣ load f z S := by
  let p v := if v ∈ S then (1:ℤ) else 0
  have zero := dot_flux f z p
  rw [h,dotProduct_zero] at zero
  rw [← sub_zero (load f z S),zero,load,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  have d := dvd_mul_of_dvd_right (edge_even S (f i)) (z i)
  simpa [mul_sub,mul_ite,Values,p] using d

theorem binaryValid :
    ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (x : I → ℤ),
      bits x → flux f x = 0 → Feasible f x := by
  intro V I _ _ f x hb flow
  have nn (i) : 0 ≤ x i := by rcases hb i with h|h <;> simp [h]
  refine ⟨nn,flow,fun S e hit ↦ ?_⟩
  have pos : x e ≤ load f x S := by
    unfold load
    rw [← add_sum_erase _ _ (mem_univ e),ite_eq_left hit]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ by split; exact nn _; exact le_rfl)
  have := load_even flow S
  have := hb e
  omega

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # An improving flip suffices for signed binary optimization -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (d : Fin n → ℤ) (c x : Fin m → ℤ)

def graphCode : Value := .pair (.idx n) (.integerMatrix (Matrix.of (Values f)))

def Improves :=
  bits x ∧ flux f x = 0 ∧ c ⬝ᵥ x ≤ 0 ∧
    ∀ y, bits y → flux f y = 0 → (m : ℤ) * (c ⬝ᵥ x) ≤ c ⬝ᵥ y

def Optimal (yes : Prop) :=
  (yes → bits x ∧ flux f x = d) ∧
    ∀ y, bits y → flux f y = d → yes ∧ c ⬝ᵥ x ≤ c ⬝ᵥ y

def Step : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ graphCode (f i)) → BitData src (fun i ↦ .integerVector (c i)) →
    ∃ x : ∀ i, Fin (m i) → ℤ, BitData src (fun i ↦ .integerVector (x i)) ∧
      ∀ i, Improves (f i) (c i) (x i)

def Optimize : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {d : ∀ i, Fin (n i) → ℤ}
    {c : ∀ i, Fin (m i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ graphCode (f i)) → BitData src (fun i ↦ .integerVector (d i)) →
    BitData src (fun i ↦ .integerVector (c i)) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Fin (m i) → ℤ),
      BitData src (fun i ↦ .pair (.bit (decide (yes i))) (.integerVector (x i))) ∧
      ∀ i, Optimal (f i) (d i) (c i) (x i) (yes i)

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end

/-! # Residual darts for binary circulations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

open Finset Matrix
open scoped Classical

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (c x z : Fin m → ℤ)

def reverse {V : Type} (e : Dart V) : Dart V := ⟨e.head,e.tail,e.diff.symm⟩

def orient (i : Fin m) := if x i = 0 then f i else reverse (f i)

def price (i : Fin m) := if x i = 0 then c i else -c i

def toggle (i : Fin m) := if x i = 0 then z i else 1 - z i

def good := bits x ∧ flux f x = 0

theorem change (i : Fin m) (v : Fin n) :
    Values (orient f x) i v = if x i = 0 then Values f i v else -Values f i v := by
  by_cases h : x i = 0 <;> simp [Values,orient,reverse,Dart.val,h]

theorem toggle_twice : toggle x (toggle x z) = z := by
  ext i
  by_cases h : x i = 0 <;> simp [toggle,h]

theorem toggle_bits (hz : bits z) : bits (toggle x z) := by
  intro i
  rcases hz i with h | h <;> by_cases hx : x i = 0 <;> simp [toggle,hx,h]

theorem cost_add (hx : bits x) : c ⬝ᵥ toggle x z = c ⬝ᵥ x + price c x ⬝ᵥ z := by
  unfold dotProduct
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases hx i with h | h <;> simp [price,toggle,h]
  ring

theorem flux_add (hx : bits x) : flux f (toggle x z) = flux f x + flux (orient f x) z := by
  ext v
  simp only [Pi.add_apply,flux_apply,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [change]
  rcases hx i with h | h <;> simp [toggle,h]
  ring

structure Progress (y : Fin m → ℤ) : Prop where
  feasible : good f y
  decrease : c ⬝ᵥ y ≤ c ⬝ᵥ x
  gap : ∀ w, good f w → c ⬝ᵥ x - c ⬝ᵥ w ≤ m * (c ⬝ᵥ x - c ⬝ᵥ y)

theorem progress (hx : good f x) (hz : Improves (orient f x) (price c x) z) :
    Progress f c x (toggle x z) := by
  obtain ⟨bx,hx⟩ := hx
  obtain ⟨bz,hz,hc,dec⟩ := hz
  refine ⟨⟨toggle_bits x z bz, by rw [flux_add _ _ _ bx,hx,hz,add_zero]⟩,?_,?_⟩
  · rw [cost_add _ _ _ bx]
    omega
  intro y hy
  have hf := flux_add f x (toggle x y) bx
  rw [toggle_twice,hx,hy.2,zero_add] at hf
  have hm := dec _ (toggle_bits x y hy.1) hf.symm
  have he := cost_add c x (toggle x y) bx
  rw [toggle_twice] at he
  rw [cost_add _ _ _ bx,he]
  linarith

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Moves

end

/-! # A compact linear program for a signed direction or a cut potential -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

abbrev Row (I : Type) := Bool ⊕ I ⊕ (I × I × Bool)
abbrev Col (V I : Type) := Fin 1 ⊕ V ⊕ (I × V) ⊕ (I × I)

variable {V I : Type}

def u {T : Type} (i j : T) : ℤ := if i = j then 1 else 0

def cap (trial b : Bool) : ℤ := if trial || b then 1 else -1

def slope (i j : I) (b : Bool) : ℤ :=
  if i = j then (if b then -1 else 0) else sgn b

def factor (i j : I) (b : Bool) : ℤ :=
  if i = j ∧ b = false then 1 else -1

variable [LinearOrder V]

def low (d : Dart V) := min d.tail.1 d.head.1
def high (d : Dart V) := max d.tail.1 d.head.1
def axis (d : Dart V) (v : V) := u (low d) v - u (high d) v

def entry (f : I → Dart V) (trial : Bool) : Row I → Col V I → ℤ
  | .inl b, .inl _ => cap trial b
  | .inr (.inl _), .inl _ => 1
  | .inr (.inl j), .inr (.inl v) => Values f j v
  | .inr (.inl j), .inr (.inr (.inr (_,k))) => u j k
  | .inr (.inr (i,j,b)), .inr (.inr (.inl (l,v))) => slope i j b * u i l * axis (f j) v
  | .inr (.inr (i,j,b)), .inr (.inr (.inr p)) => factor i j b * u (i,j) p
  | _, _ => 0

def model (f : I → Dart V) (c : I → ℤ) (trial : Bool) : Problem (Row I) (Col V I) where
  A := Matrix.of (entry f trial)
  b := Sum.elim (fun _ ↦ 0) (Sum.elim c (fun _ ↦ 0))
  c := Sum.elim (fun _ ↦ if trial then 1 else 0)
    (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun p ↦ if trial then 0 else u p.1 p.2)))

variable {K : Type}

def point (t : K) (p : V → K) (h : I → V → K) (b : I → I → K) : Col V I → K :=
  Sum.elim (fun _ ↦ t) (Sum.elim p (Sum.elim (Function.uncurry h) (Function.uncurry b)))

def rate (x : Col V I → K) := x (.inl 0)
def price (x : Col V I → K) (v : V) := x (.inr (.inl v))
def level (x : Col V I → K) (i : I) (v : V) := x (.inr (.inr (.inl (i,v))))
def charge (x : Col V I → K) (i j : I) := x (.inr (.inr (.inr (i,j))))
def usage (y : Row I → K) (i : I) := y (.inr (.inl i))

variable [Fintype V] [Fintype I]

def gain (z : I → ℤ) := ∑ i, z i

structure Density (f : I → Dart V) (c z : I → ℤ) (p a : ℤ) : Prop where
  scale : 0 < p
  sign : a ≤ 0
  compare : ∀ x, bits x → flux f x = 0 → a * gain x ≤ p * (c ⬝ᵥ x)
  feasible : Feasible f z
  tight : p * (c ⬝ᵥ z) = a * gain z
  detects : a < 0 → 0 < gain z

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Evaluating the auxiliary inequalities over two coefficient rings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {K : Type} [CommRing K] (k : ℤ →+* K) (x : Col V I → K)

theorem cap_row (d : Bool) :
    ((model f c trial).A.map k *ᵥ x) (.inl d) = k (cap trial d) * rate x := by
  simp [mulVec,dotProduct, Fintype.sum_sum_type, model,entry,rate]

theorem main_row (j : I) :
    ((model f c trial).A.map k *ᵥ x) (.inr (.inl j)) =
      rate x + ((k ∘ Values f j) ⬝ᵥ price x + ∑ i, charge x i j) := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,model,entry,
    rate,price,charge,u,apply_ite,ite_mul]

theorem bound_row (i j : I) (d : Bool) :
    ((model f c trial).A.map k *ᵥ x) (.inr (.inr (i,j,d))) =
      k (slope i j d) * (level x i (low (f j)) - level x i (high (f j))) +
      k (factor i j d) * charge x i j := by
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,model,Matrix.map_apply,
    Matrix.of_apply,entry,map_zero,zero_mul,sum_const_zero,zero_add,map_mul,axis,map_sub]
  have fact {T : Type} (a b : T) : k (u a b) = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [u,h]
  simp only [fact, mul_sub, sub_mul, sum_sub_distrib]
  simp [level,charge,mul_ite,ite_mul,Prod.mk.injEq,ite_and]

theorem objective :
    (k ∘ (model f c trial).c) ⬝ᵥ x =
      if trial then rate x else ∑ i, charge x i i := by
  cases trial <;>
    simp [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,model,
      rate,charge,u,apply_ite,ite_mul]

omit [Fintype V] in
theorem rhs (y : Row I → ℤ) : (model f c trial).b ⬝ᵥ y = c ⬝ᵥ usage y := by
  simp [dotProduct,Fintype.sum_sum_type,model,usage]

section IntRows

theorem cap_int (w : Col V I → ℤ) (b : Bool) :
    ((model f c trial).A *ᵥ w) (.inl b) = cap trial b * rate w :=
  cap_row (f := f) (c := c) (trial := trial) (RingHom.id ℤ) w b

theorem main_int (w : Col V I → ℤ) (i : I) :
    ((model f c trial).A *ᵥ w) (.inr (.inl i)) =
      rate w + (Values f i ⬝ᵥ price w + ∑ j, charge w j i) :=
  main_row (f := f) (c := c) (trial := trial) (RingHom.id ℤ) w i

theorem bound_int (w : Col V I → ℤ) (i j : I) (b : Bool) :
    ((model f c trial).A *ᵥ w) (.inr (.inr (i,j,b))) =
      slope i j b * (level w i (low (f j)) - level w i (high (f j))) +
      factor i j b * charge w i j :=
  bound_row (f := f) (c := c) (trial := trial) (RingHom.id ℤ) w i j b

theorem obj_int (w : Col V I → ℤ) :
    (model f c trial).c ⬝ᵥ w = if trial then rate w else ∑ i, charge w i i :=
  objective (f := f) (c := c) (trial := trial) (RingHom.id ℤ) w

end IntRows

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone.Tariff

end

/-! # Signed prices and a polynomial list of separating shores -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Flow.Cone

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine

variable {V I : Type}

def balanced [Fintype V] (f : I → Dart V) (S : Finset V) :=
  ∃ η : V → ℤ, Signs η ∧ ∀ i, inside S (f i) → η ⬝ᵥ Values f i = 0

structure Report (V I : Type) where
  scale : ℤ
  price : V → ℤ
  loss : I → ℤ
  active : I → V → Prop
  shore : I → V → Finset V

structure Report.Valid [DecidableEq V] [Fintype V] [Fintype I] (f : I → Dart V) (c : I → ℤ)
    (t : Report V I) : Prop where
  pos : 0 < t.scale
  nonneg : ∀ i, 0 ≤ t.loss i
  bound : ∀ i, t.price ⬝ᵥ Values f i ≤ t.scale * c i + t.loss i
  hard : ∀ i v, t.active i v →
    ¬balanced f (t.shore i v) ∧ ¬balanced f (t.shore i v)ᶜ
  cover : ∀ z, bits z → flux f z = 0 →
    2 * ∑ i, t.loss i ≤ t.scale * (c ⬝ᵥ z) ∨
      ∃ i v, t.active i v ∧ load f z (t.shore i v) ≤ 2

def Report.encode {n m : ℕ} (t : Report (Fin n) (Fin m)) : Value :=
  .pair (.pair (.rat t.scale) (.integerVector t.price)) (.pair (.integerVector t.loss)
    (.vec m fun i ↦ .vec n fun v ↦ .pair (.bit (decide (t.active i v))) (.mask (t.shore i v))))

end GroupOptimization.DeltaModularIP.Shared.Flow.Cone

end
