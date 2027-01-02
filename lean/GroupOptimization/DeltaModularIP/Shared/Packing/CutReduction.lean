import Challenges.GroupConstrainedIP.GainGraphs
import GroupOptimization.DeltaModularIP.Shared.Packing.PortTree

/-!
# Cut systems with local labels

Local choices depend on at most three bits. A scope is active on a cut
when it sees both bits. Linear terms can be represented by singleton
scopes and are therefore never active. The test permits repeated cuts
with disjoint active scopes.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset GroupOptimization.Positive

variable {I G V : Type} [AddCommGroup G] [Fintype I] [Fintype V] [DecidableEq V]

def Changes (S X : Finset V) : Prop := ∃ x ∈ S, ∃ y ∈ S, x ∈ X ∧ y ∉ X

structure CutSystem (I V G : Type) [AddCommGroup G] [Fintype V] [DecidableEq V] where
  L : Finset (Finset V)
  ring : RingFamily L
  empty : ∅ ∈ L
  full : univ ∈ L
  scope : I → Finset V
  size : ∀ i, (scope i).card ≤ 3
  A : I → Finset V → Finset (Tag G)
  offers : ∀ i, ∀ X ∈ L, (A i X).Nonempty
  depends : ∀ i, ∀ X ∈ L, ∀ Y ∈ L, X ∩ scope i = Y ∩ scope i → A i X = A i Y
  uncross : ∀ i, ∀ X ∈ L, ∀ Y ∈ L, ∀ a ∈ A i X, ∀ b ∈ A i Y,
    ∃ c ∈ A i (X ∩ Y), ∃ d ∈ A i (X ∪ Y), c + d = a + b

namespace CutSystem

variable (D : CutSystem I V G)

def Admits (X : Finset V) (a : I → Tag G) : Prop := ∀ i, a i ∈ D.A i X

def Effective (X : Finset V) : Prop := ∃ a, D.Admits X a ∧ (∑ i, (a i).2) ≠ 0

def Apart (X Y : Finset V) : Prop :=
  ∀ i, Changes (D.scope i) X → ¬ Changes (D.scope i) Y

def Test (q : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ q → ∀ X : Fin m → Finset V, ∀ a : Fin m → I → Tag G,
    (∀ j, X j ∈ D.L) → (∀ j, D.Admits (X j) (a j)) →
    Pairwise (fun j k ↦ D.Apart (X j) (X k)) →
    (∑ j, ∑ i, (a j i).1) = 0 → (∑ j, ∑ i, (a j i).2) = 0

def Local {H : Type} [Fintype H] (S : H → Finset V) (w : H → ℝ) (L : ℕ) : Prop :=
  ∀ i, ∀ x ∈ D.scope i, ∀ y ∈ D.scope i, cutDistance S w x y ≤ (L : ℝ)

end CutSystem

def CutPacking : Prop :=
  ∀ q L : ℕ, ∃ b : ℕ, ∀ {G V I : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V] [Fintype I], Fintype.card G ≤ q →
    ∀ D : CutSystem I V G, D.Test q →
    ∀ {H : Type} [Fintype H] (S : H → Finset V) (w : H → ℝ),
      (∀ h, S h ∈ D.L) → (∀ h, D.Effective (S h)) → (∀ h, 0 ≤ w h) →
      D.Local S w L → (∑ h, w h) ≤ (b : ℝ)

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Cographic transfers as cyclic differences of three bits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset
open scoped Classical

namespace Corner

variable {V I G : Type} [DecidableEq V] [AddCommGroup G] [Fintype I]

def delta (x : Fin 3 → ℤ) : Transfer := fun j ↦ x (j-1) - x j

def bits (c : Fin 3 → V) (X : Finset V) : Fin 3 → ℤ := fun j ↦ if c j ∈ X then 1 else 0

def trace (c : Fin 3 → V) (X : Finset V) : Transfer := delta (bits c X)

def Rule (T : I → TransferTable G) (c : I → Fin 3 → V) (q : ℕ) : Prop :=
  ∀ (x : V → ℤ) (a : I → Tag G),
    (∀ i, (T i).Request q (delta (x ∘ c i)) (a i)) →
    (∑ i, (a i).1) = 0 → (∑ i, (a i).2) = 0

end Corner

def CornerPacking : Prop :=
  ∀ q L : ℕ, ∃ b : ℕ, ∀ {G V I : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V] [Fintype I], Fintype.card G ≤ q →
    ∀ (T : I → TransferTable G) (c : I → Fin 3 → V), Corner.Rule T c q →
    ∀ {H : Type} [Fintype H] (S : H → Finset V) (a : H → I → Tag G) (w : H → ℝ),
      (∀ h i, (T i).allow (Corner.trace (c i) (S h)) (a h i)) →
      (∀ h, (∑ i, (a h i).2) ≠ 0) → (∀ h, 0 ≤ w h) →
      (∀ i, (∑ h, if Corner.trace (c i) (S h) ∈ (T i).high then 0 else w h) ≤ (L : ℝ)) →
      (∑ h, w h) ≤ (b : ℝ)

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Traces of three-bit cuts

A trace is the sum of the contributions of its selected positions.
The three contributions sum to zero. In particular one can read a
nonconstant pattern from its singleton side, with the appropriate sign.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]

def basis (j : Fin 3) := delta (fun p ↦ if p = j then 1 else 0)

def picked (c : Fin 3 → V) (X : Finset V) := univ.filter (fun j ↦ c j ∈ X)

@[simp] theorem mem_picked {c : Fin 3 → V} {X : Finset V} {j : Fin 3} :
    j ∈ picked c X ↔ c j ∈ X := by simp [picked]

theorem sum_basis (S : Finset (Fin 3)) :
    ∑ j ∈ S, basis j = delta (fun j ↦ if j ∈ S then 1 else 0) := by
  funext p
  simp [basis, delta, Finset.sum_apply, sum_sub_distrib]

theorem all_zero : ∑ j, basis j = 0 := by
  rw [sum_basis]
  ext
  simp [delta]

theorem read_sum (c : Fin 3 → V) (X : Finset V) :
    trace c X = ∑ j ∈ picked c X, basis j := by
  rw [sum_basis]
  simp [trace]
  rfl

theorem read_compl (c : Fin 3 → V) (X : Finset V) :
    trace c X = -(∑ j ∈ (picked c X)ᶜ, basis j) := by
  rw [read_sum, eq_neg_iff_add_eq_zero, sum_add_sum_compl, all_zero]

theorem tiny (c : Fin 3 → V) (X : Finset V) : Tiny (trace c X) := by
  intro p
  simp only [trace, delta, bits]
  split_ifs <;> decide

theorem modular (c : Fin 3 → V) (X Y : Finset V) :
    trace c (X ∩ Y) + trace c (X ∪ Y) = trace c X + trace c Y := by
  have inter : picked c (X ∩ Y) = picked c X ∩ picked c Y := by ext; simp
  have union : picked c (X ∪ Y) = picked c X ∪ picked c Y := by ext; simp
  simp only [read_sum, inter, union]
  rw [add_comm, sum_union_inter]

theorem diff (c : Fin 3 → V) (X Y : Finset V) :
    trace c X - trace c (X ∩ Y) = trace c (X \ Y) := by
  have eq : picked c (X \ Y) = picked c X \ picked c (X ∩ Y) := by
    ext
    simp
    tauto
  have le : picked c (X ∩ Y) ⊆ picked c X :=
    fun _ hj ↦ mem_picked.mpr (mem_inter.mp (mem_picked.mp hj)).1
  simp only [read_sum, eq, sum_sdiff_eq_sub le]

theorem trace_sum {m : ℕ} (c : Fin 3 → V) (X : Fin m → Finset V) :
    delta ((fun v ↦ ∑ j, if v ∈ X j then 1 else 0) ∘ c) =
      ∑ j, trace c (X j) := by
  funext p
  simp [delta, trace, bits, Finset.sum_apply, sum_sub_distrib]

end GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

end

/-! # The low scope of a corner

Keep the vertices whose singleton transfers are outside the high
subgroup. The scope sees both bits precisely when the trace is low.
This also works when two or more positions read the same vertex.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]
variable {T : TransferTable G} {c : Fin 3 → V} {X Y : Finset V}

def low (T : TransferTable G) (c : Fin 3 → V) : Finset V :=
  (univ.filter (fun j ↦ basis j ∉ T.high)).image c

theorem low_size (T : TransferTable G) (c : Fin 3 → V) : (low T c).card ≤ 3 := by
  unfold low
  exact card_image_le.trans ((card_filter_le ..).trans (by simp))

theorem mem_low {v : V} : v ∈ low T c ↔ ∃ j, basis j ∉ T.high ∧ c j = v := by
  simp [low]

theorem high_of_miss (h : ∀ v ∈ low T c, v ∉ X) : trace c X ∈ T.high := by
  rw [read_sum]
  apply T.high.sum_mem
  intro j hj
  by_contra outside
  exact h (c j) (mem_low.mpr ⟨j, outside, rfl⟩) (mem_picked.mp hj)

theorem changes_of_low (h : trace c X ∉ T.high) : Changes (low T c) X := by
  have hit : ∃ v ∈ low T c, v ∈ X := by
    by_contra! miss
    exact h (high_of_miss miss)
  obtain ⟨v, hv, hx⟩ := hit
  by_contra no
  apply h
  rw [read_compl]
  apply T.high.neg_mem
  apply T.high.sum_mem
  intro j hj
  by_contra outside
  exact no ⟨v, hv, c j, mem_low.mpr ⟨j, outside, rfl⟩, hx,
    fun hj' ↦ (mem_compl.mp hj) (mem_picked.mpr hj')⟩

theorem low_of_changes (h : Changes (low T c) X) : trace c X ∉ T.high := by
  obtain ⟨x, hx, y, hy, yes, no⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_low.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_low.mp hy
  have single {S : Finset (Fin 3)} {p : Fin 3} (hp : p ∈ S) (size : S.card ≤ 1) :
      S = {p} := by
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by simpa using size)).symm
  by_cases small : (picked c X).card ≤ 1
  · rw [read_sum, single (mem_picked.mpr yes) small, sum_singleton]
    exact hi
  have other : (picked c X)ᶜ.card ≤ 1 := by
    rw [card_compl, Fintype.card_fin]
    omega
  have off : j ∈ (picked c X)ᶜ := mem_compl.mpr fun h ↦ no (mem_picked.mp h)
  rw [read_compl, single off other, sum_singleton, neg_mem_iff]
  exact hj

theorem free_diff (same : X ∩ low T c = Y ∩ low T c) :
    trace c X - trace c (X ∩ Y) ∈ T.high := by
  rw [diff]
  apply high_of_miss
  intro v hv mem
  obtain ⟨inX, outY⟩ := mem_sdiff.mp mem
  exact outY (mem_inter.mp (same ▸ (show v ∈ X ∩ low T c from mem_inter.mpr ⟨inX, hv⟩))).1

end GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

end

/-! # Removing the linear price

A residual offer is the original tag minus the price of the trace.
Adding a tiny high transfer preserves these offers whenever the result
is tiny. Passing through the intersection connects any two cuts agreeing
on the low scope.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]
variable {T : TransferTable G} {c : Fin 3 → V} {X Y : Finset V}
  {s t : Transfer} {a b : Tag G}

def offers (T : TransferTable G) (t : Transfer) : Finset (Tag G) :=
  (T.finite t).toFinset.image (fun b ↦ b - T.price t)

theorem mem_offers : a ∈ offers T t ↔ T.allow t (a + T.price t) := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    rw [sub_add_cancel]
    exact (T.finite t).mem_toFinset.mp hb
  intro h
  exact mem_image.mpr ⟨_, (T.finite t).mem_toFinset.mpr h, add_sub_cancel_right ..⟩

theorem offers_zero (T : TransferTable G) : 0 ∈ offers T 0 := by
  rw [mem_offers, map_zero, add_zero]
  exact T.zero

theorem offers_add (ha : a ∈ offers T s) (hb : b ∈ offers T t) (st : Tiny (s + t)) :
    a + b ∈ offers T (s + t) := by
  rw [mem_offers, map_add, add_add_add_comm]
  exact T.add _ _ _ _ (mem_offers.mp ha) (mem_offers.mp hb) st

private theorem transport (high : t - s ∈ T.high) (ht : Tiny t) (small : Tiny (t - s)) :
    offers T s ⊆ offers T t := by
  have pure : 0 ∈ offers T (t - s) := by
    rw [mem_offers, zero_add]
    exact T.pure _ high small
  intro a ha
  simpa using offers_add ha pure (by simpa using ht)

private theorem via_inter (same : X ∩ low T c = Y ∩ low T c) :
    offers T (trace c X) = offers T (trace c (X ∩ Y)) := by
  have hi := free_diff same
  have sm : Tiny (trace c X - trace c (X ∩ Y)) := by rw [diff]; exact tiny _ _
  apply Subset.antisymm
  · refine transport ?_ (tiny _ _) ?_
    · rw [← neg_sub]
      exact T.high.neg_mem hi
    · rw [← neg_sub]
      intro j
      simpa only [Pi.neg_apply, abs_neg] using sm j
  exact transport hi (tiny _ _) sm

theorem depends (same : X ∩ low T c = Y ∩ low T c) :
    offers T (trace c X) = offers T (trace c Y) := by
  rw [via_inter same, via_inter same.symm, inter_comm Y X]

end GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

end

/-! # Uncrossing two residual offers

Comparable three-bit patterns keep the two offers in order. With
incomparable patterns, either the meet is empty or the join is full
on the three positions. This constant pattern receives the zero offer,
and the other receives the sum.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]

private theorem extremes (A B : Finset (Fin 3)) (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A) :
    A ∩ B = ∅ ∨ A ∪ B = univ := by
  have first : (A ∩ B).card < A.card :=
    card_lt_card ⟨inter_subset_left, fun h ↦ ab (h.trans inter_subset_right)⟩
  have second : A.card < (A ∪ B).card :=
    card_lt_card ⟨subset_union_left, fun h ↦ ba (subset_union_right.trans h)⟩
  by_cases empty : A ∩ B = ∅
  · exact Or.inl empty
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  right
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, Fintype.card_fin]
  omega

variable {T : TransferTable G} {c : Fin 3 → V} {X Y : Finset V} {a b : Tag G}

theorem uncross (ha : a ∈ offers T (trace c X)) (hb : b ∈ offers T (trace c Y)) :
    ∃ u ∈ offers T (trace c (X ∩ Y)), ∃ v ∈ offers T (trace c (X ∪ Y)), u + v = a + b := by
  have meet : trace c (X ∩ Y) = ∑ j ∈ picked c X ∩ picked c Y, basis j := by
    rw [read_sum, show picked c (X ∩ Y) = picked c X ∩ picked c Y by ext; simp]
  have join : trace c (X ∪ Y) = ∑ j ∈ picked c X ∪ picked c Y, basis j := by
    rw [read_sum, show picked c (X ∪ Y) = picked c X ∪ picked c Y by ext; simp]
  by_cases xy : picked c X ⊆ picked c Y
  · rw [meet, join, inter_eq_left.mpr xy, union_eq_right.mpr xy, ← read_sum, ← read_sum]
    exact ⟨a, ha, b, hb, rfl⟩
  by_cases yx : picked c Y ⊆ picked c X
  · rw [meet, join, inter_eq_right.mpr yx, union_eq_left.mpr yx, ← read_sum, ← read_sum]
    exact ⟨b, hb, a, ha, add_comm ..⟩
  have eq := modular c X Y
  rcases extremes _ _ xy yx with empty|full
  · rw [empty, sum_empty] at meet
    rw [meet, zero_add] at eq
    rw [meet, eq]
    exact ⟨0, offers_zero _, a + b, offers_add ha hb (eq ▸ tiny c (X ∪ Y)), zero_add _⟩
  rw [full, all_zero] at join
  rw [join, add_zero] at eq
  rw [join, eq]
  exact ⟨a + b, offers_add ha hb (eq ▸ tiny c (X ∩ Y)), 0, offers_zero _, add_zero _⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

end

/-! # The cut system for a family of corners

Use one residual table per corner and one singleton table per bit.
The singleton tables return the linear part of the price and do not
contribute any active scopes. A cut belongs to the domain exactly when
every residual table is nonempty.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]

abbrev Index (I : Type) := I ⊕ I × Fin 3

variable (T : I → TransferTable G) (c : I → Fin 3 → V)

def fixed (X : Finset V) (i : I) (j : Fin 3) : Tag G :=
  if c i j ∈ X then (T i).price (basis j) else 0

theorem fixed_sum (X : Finset V) (i : I) :
    ∑ j, fixed T c X i j = (T i).price (trace (c i) X) := by
  rw [read_sum, map_sum, picked, sum_filter]
  rfl

def support : Index I → Finset V
  | .inl i => low (T i) (c i)
  | .inr (i, j) => {c i j}

def table : Index I → Finset V → Finset (Tag G)
  | .inl i, X => offers (T i) (trace (c i) X)
  | .inr (i, j), X => {fixed T c X i j}

private theorem table_uncross (i : Index I) (X Y : Finset V)
    (a : Tag G) (ha : a ∈ table T c i X) (b : Tag G) (hb : b ∈ table T c i Y) :
    ∃ u ∈ table T c i (X ∩ Y), ∃ v ∈ table T c i (X ∪ Y), u + v = a + b := by
  rcases i with i|⟨i, j⟩
  · exact uncross ha hb
  simp only [table, mem_singleton] at ha hb
  subst a b
  refine ⟨_, mem_singleton_self _, _, mem_singleton_self _, ?_⟩
  by_cases hx : c i j ∈ X <;> by_cases hy : c i j ∈ Y <;> simp [fixed, hx, hy]

variable [Fintype V]

def domain : Finset (Finset V) :=
  univ.filter (fun X ↦ ∀ i, (offers (T i) (trace (c i) X)).Nonempty)

theorem mem_domain {X : Finset V} :
    X ∈ domain T c ↔ ∀ i, (offers (T i) (trace (c i) X)).Nonempty := by
  simp [domain]

private theorem closed {X Y} (hx : X ∈ domain T c) (hy : Y ∈ domain T c) :
    X ∩ Y ∈ domain T c ∧ X ∪ Y ∈ domain T c := by
  have both (i) : (offers (T i) (trace (c i) (X ∩ Y))).Nonempty ∧
      (offers (T i) (trace (c i) (X ∪ Y))).Nonempty := by
    obtain ⟨a, ha⟩ := (mem_domain T c).mp hx i
    obtain ⟨b, hb⟩ := (mem_domain T c).mp hy i
    obtain ⟨u, hu, v, hv, _⟩ := uncross ha hb
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact ⟨(mem_domain T c).mpr fun i ↦ (both i).1, (mem_domain T c).mpr fun i ↦ (both i).2⟩

def system : CutSystem (Index I) V G where
  L := domain T c
  ring := ⟨fun _ hx _ hy ↦ (closed T c hx hy).2, fun _ hx _ hy ↦ (closed T c hx hy).1⟩
  empty := by
    apply (mem_domain T c).mpr
    intro i
    rw [show trace (c i) ∅ = 0 by ext; simp [trace, delta, bits]]
    exact ⟨0, offers_zero _⟩
  full := by
    apply (mem_domain T c).mpr
    intro i
    rw [show trace (c i) univ = 0 by ext; simp [trace, delta, bits]]
    exact ⟨0, offers_zero _⟩
  scope := support T c
  size := by
    rintro (i|⟨i, j⟩)
    · exact low_size _ _
    simp [support]
  A := table T c
  offers := by
    rintro (i|⟨i, j⟩) X hX
    · exact (mem_domain T c).mp hX i
    exact ⟨_, mem_singleton_self _⟩
  depends := by
    rintro (i|⟨i, j⟩) X _ Y _ same
    · exact depends same
    have mem := congrArg (fun S ↦ c i j ∈ S) same
    simp only [support, mem_inter, mem_singleton, and_true, eq_iff_iff] at mem
    simp [table, fixed, mem]
  uncross := fun i X _ Y _ ↦ table_uncross T c i X Y

end GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

end

/-! # Passing tags between corners and cuts

Recombine each residual tag with its three singleton prices. This
recovers an allowed tag and preserves both components of the total.
Conversely, subtracting those prices embeds any allowed assignment.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]
variable [Fintype V] {T : I → TransferTable G} {c : I → Fin 3 → V} {X : Finset V}

def decode (a : Index I → Tag G) (i : I) : Tag G :=
  a (.inl i) + ∑ j, a (.inr (i, j))

theorem allowed {a : Index I → Tag G} (ha : (system T c).Admits X a) (i : I) :
    (T i).allow (trace (c i) X) (decode a i) := by
  have right (j) : a (.inr (i, j)) = fixed T c X i j :=
    mem_singleton.mp (ha (.inr (i, j)))
  rw [decode, sum_congr rfl (fun j _ ↦ right j), fixed_sum]
  exact mem_offers.mp (ha (.inl i))

variable [Fintype I]

theorem total (a : Index I → Tag G) : ∑ i, decode a i = ∑ j, a j := by
  unfold Index at *
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [decode, sum_add_distrib]

theorem effective {a : I → Tag G}
    (ok : ∀ i, (T i).allow (trace (c i) X) (a i)) (nz : (∑ i, (a i).2) ≠ 0) :
    X ∈ (system T c).L ∧ (system T c).Effective X := by
  let b : Index I → Tag G := Sum.elim (fun i ↦ a i - (T i).price (trace (c i) X))
    (fun p ↦ fixed T c X p.1 p.2)
  have ha : (system T c).Admits X b := by
    rintro (i|⟨i, j⟩)
    · apply mem_offers.mpr
      change (T i).allow _ (a i - (T i).price _ + (T i).price _)
      rw [sub_add_cancel]
      exact ok i
    exact mem_singleton_self _
  have eq : decode b = a := by
    funext i
    simp [decode, b, fixed_sum]
  refine ⟨(mem_domain T c).mpr fun i ↦ ⟨_, ha (.inl i)⟩, b, ha, ?_⟩
  rw [← Prod.snd_sum, ← total, eq, Prod.snd_sum]
  exact nz

end GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

end

/-! # The short-family test for a corner system

A disjoint family of cuts has at most one low trace per corner. The
remaining high traces give a bounded correction to that corner. The
combined transfers are the cyclic differences of the common integer
potential counting how many cuts contain each vertex.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]
variable [Fintype V] [Fintype I] {T : I → TransferTable G} {c : I → Fin 3 → V}
  {q : ℕ}

theorem test (rule : Rule T c q) : (system T c).Test q := by
  intro m size X a _ ok apart zero
  let x := fun v ↦ ∑ j, if v ∈ X j then (1 : ℤ) else 0
  let b := fun i ↦ ∑ j, decode (a j) i
  have request (i) : (T i).Request q (delta (x ∘ c i)) (b i) := by
    unfold x b
    rw [trace_sum]
    apply MatrixTables.request size (fun j ↦ allowed (ok j) i)
    intro j k ne lowJ
    by_contra lowK
    exact apart ne (.inl i) (changes_of_low lowJ) (changes_of_low lowK)
  have eq : ∑ i, b i = ∑ j, ∑ l, a j l := by
    unfold b
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ total (a j)
  have label := congrArg Prod.fst eq
  have value := congrArg Prod.snd eq
  simp only [Prod.fst_sum] at label
  simp only [Prod.snd_sum] at value
  exact value.symm.trans (rule x b request (label.trans zero))

end GroupOptimization.DeltaModularIP.Shared.Packing.CutReduction

end

/-! # Reducing corner packing to cut packing

Every pair in a low scope is separated only by cuts with low trace.
Singleton price scopes have distance zero. Thus the cut packing
estimate applies with the original parameters and unchanged weights.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Corner CutReduction
open scoped Classical

private theorem distances {V I G H : Type} [DecidableEq V] [Fintype V]
    [AddCommGroup G] [Fintype H] {L : ℕ} {T : I → TransferTable G}
    {c : I → Fin 3 → V} {S : H → Finset V} {w : H → ℝ}
    (nn : ∀ h, 0 ≤ w h)
    (load : ∀ i, (∑ h, if trace (c i) (S h) ∈ (T i).high then 0 else w h) ≤ (L : ℝ)) :
    (system T c).Local S w L := by
  rintro (i|⟨i, j⟩) x hx y hy
  · change x ∈ low (T i) (c i) at hx
    change y ∈ low (T i) (c i) at hy
    refine (sum_le_sum fun h _ ↦ ?_).trans (load i)
    by_cases same : x ∈ S h ↔ y ∈ S h
    · rw [ite_eq_left same]
      split
      · exact le_rfl
      exact nn h
    have active : Changes (low (T i) (c i)) (S h) := by
      by_cases hit : x ∈ S h
      · exact ⟨x, hx, y, hy, hit, fun mem ↦ same (iff_of_true hit mem)⟩
      exact ⟨y, hy, x, hx, by_contra fun miss ↦ same (iff_of_false hit miss), hit⟩
    rw [ite_eq_right same, ite_eq_right (low_of_changes active)]
  · have eq : x = y := (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    simp [eq, cutDistance]

theorem cutReduction :
    CutPacking → CornerPacking := by
  intro packing q L
  obtain ⟨b, bound⟩ := packing q L
  refine ⟨b, ?_⟩
  intro G V I _ _ _ _ _ size T c rule H _ S a w ok nz nn load
  have cuts (h) := effective (T := T) (c := c) (X := S h) (a := a h) (ok h) (nz h)
  exact bound size (system T c) (test rule) S w (fun h ↦ (cuts h).1)
    (fun h ↦ (cuts h).2) nn (distances nn load)

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Endpoint transversals on a lattice interval

For each endpoint a reference label forces zero value throughout the
interval. A useful pin is comparable to a vertex in a cover on which
effectiveness changes. Implications here may be a preorder.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

namespace CutSystem

variable {V I G : Type} [DecidableEq V] [Fintype V] [Fintype I] [AddCommGroup G]
  (D : CutSystem I V G)

def Implies (x y : V) : Prop := ∀ X ∈ D.L, x ∈ X → y ∈ X

def Critical (x : V) : Prop :=
  ∃ X ∈ D.L, ∃ Y ∈ D.L, X ⊆ Y ∧ x ∈ Y \ X ∧
    (∀ y ∈ Y \ X, D.Implies x y ∧ D.Implies y x) ∧
    ¬ (D.Effective X ↔ D.Effective Y)

def Safe (X Y E : Finset V) : Prop :=
  ¬ D.Effective E ∧ ∃ a, D.Admits E a ∧
    ∀ Z ∈ D.L, X ⊆ Z → Z ⊆ Y → ∀ b, D.Admits Z b →
     (∑ i, (b i).1) = ∑ i, (a i).1 → (∑ i, (b i).2) = 0

def Useful (X Y : Finset V) (v : V) : Prop :=
  v ∈ Y \ X ∧ ∃ x ∈ Y \ X, D.Critical x ∧ (D.Implies x v ∨ D.Implies v x)

end CutSystem

def IntervalPins : Prop :=
  ∀ q : ℕ, ∃ k : ℕ, ∀ {G V I : Type} [AddCommGroup G] [Fintype G]
    [Fintype V] [DecidableEq V] [Fintype I], Fintype.card G ≤ q →
    ∀ (D : CutSystem I V G) (X Y : Finset V), X ∈ D.L → Y ∈ D.L → X ⊆ Y →
      D.Safe X Y X → D.Safe X Y Y →
      ∃ P : Finset V, P.card ≤ k ∧ (∀ v ∈ P, D.Useful X Y v) ∧
        ∀ Z ∈ D.L, X ⊆ Z → Z ⊆ Y → D.Effective Z → Changes P Z

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Translating the bottom of a safe interval to the empty set -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.IntervalPins

open Finset GroupOptimization.Positive
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V]
  {D : CutSystem I V G} {X Y Z W U : Finset V}

theorem join (hX : X ∈ D.L) (hY : Y ∈ D.L) : X ∪ Y ∈ D.L :=
  D.ring.supClosed hX hY

theorem meet (hX : X ∈ D.L) (hY : Y ∈ D.L) : X ∩ Y ∈ D.L :=
  D.ring.infClosed hX hY

/-- If every choice is ineffective, changing one label cannot change
its value component. -/
theorem fixed [Fintype I] (quiet : ¬ D.Effective X) {a : I → Tag G} (ha : D.Admits X a)
    (i : I) (b : Tag G) (hb : b ∈ D.A i X) : b.2 = (a i).2 := by
  let c := Function.update a i b
  have ok : D.Admits X c := by
    intro j
    by_cases eq : j = i
    · simpa [c, eq] using hb
    simpa [c, eq] using ha j
  have val (f : I → Tag G) (hf : D.Admits X f) : (∑ j, (f j).2) = 0 :=
    by_contra fun nz ↦ quiet ⟨f, hf, nz⟩
  have eq := (val c ok).trans (val a ha).symm
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j ↦ (a j).2) (mem_univ i)] at eq
  have rest : (∑ j ∈ univ.erase i, (c j).2) = ∑ j ∈ univ.erase i, (a j).2 :=
    sum_congr rfl fun j hj ↦ by simp [c, ne_of_mem_erase hj]
  rw [rest, add_right_inj] at eq
  simpa [c] using eq

/-- Translation by X may keep redundant bits of X. Every interval
member Z is also represented by the canonical difference Z ∖ X. -/
def shifted (D : CutSystem I V G) (X Y : Finset V) : Finset (Finset V) :=
  univ.filter fun U ↦ X ∪ U ∈ D.L ∧ U ⊆ Y

theorem mem_shift : U ∈ shifted D X Y ↔ X ∪ U ∈ D.L ∧ U ⊆ Y := by simp [shifted]

theorem shift_ring : RingFamily (shifted D X Y) := by
  constructor
  · intro U hu W hw
    obtain ⟨mu, su⟩ := mem_shift.mp hu
    obtain ⟨mw, sw⟩ := mem_shift.mp hw
    refine mem_shift.mpr ⟨?_, union_subset su sw⟩
    have eq : X ∪ (U ∪ W) = (X ∪ U) ∪ (X ∪ W) := by ext; simp; tauto
    rw [eq]
    exact join mu mw
  intro U hu W hw
  obtain ⟨mu, su⟩ := mem_shift.mp hu
  obtain ⟨mw, _⟩ := mem_shift.mp hw
  refine mem_shift.mpr ⟨?_, (inter_subset_left.trans su)⟩
  rw [union_inter_distrib_left]
  exact meet mu mw

theorem shift_depends (i : I) (hu : U ∈ shifted D X Y) (hw : W ∈ shifted D X Y)
    (eq : U ∩ D.scope i = W ∩ D.scope i) :
    D.A i (X ∪ U) = D.A i (X ∪ W) := by
  apply D.depends i _ (mem_shift.mp hu).1 _ (mem_shift.mp hw).1
  rw [union_inter_distrib_right, union_inter_distrib_right, eq]

theorem shift_uncross (i : I) (hu : U ∈ shifted D X Y) (hw : W ∈ shifted D X Y)
    {a b : Tag G} (ha : a ∈ D.A i (X ∪ U)) (hb : b ∈ D.A i (X ∪ W)) :
    ∃ c ∈ D.A i (X ∪ (U ∩ W)), ∃ d ∈ D.A i (X ∪ (U ∪ W)), c + d = a + b := by
  have eq : X ∪ (U ∪ W) = (X ∪ U) ∪ (X ∪ W) := by ext; simp; tauto
  rw [union_inter_distrib_left, eq]
  exact D.uncross i _ (mem_shift.mp hu).1 _ (mem_shift.mp hw).1 _ ha _ hb

end GroupOptimization.DeltaModularIP.Shared.Packing.IntervalPins

end

/-!
# Locating a critical class above a pin

Inside a minimal effective W, extend the lower endpoint maximally
while omitting the pin. Then extend again to a maximal proper member
below W. The final difference is one implication class, and every
member of that class forces the pin.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.IntervalPins

open Finset GroupOptimization.Positive
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V]
  {D : CutSystem I V G} {X Y Z W U : Finset V}

private theorem step (hu : U ∈ D.L) (hw : W ∈ D.L) (sub : U ⊆ W)
    (hz : Z ∈ D.L) {x : V} (hx : x ∈ W \ U) (hit : x ∈ Z) :
    U ∪ (W ∩ Z) ∈ D.L ∧ U ⊂ U ∪ (W ∩ Z) ∧ U ∪ (W ∩ Z) ⊆ W := by
  obtain ⟨xw, xu⟩ := mem_sdiff.mp hx
  exact ⟨join hu (meet hw hz), ⟨subset_union_left, fun le ↦
    xu (le (mem_union_right _ (mem_inter.mpr ⟨xw, hit⟩)))⟩,
    union_subset sub inter_subset_left⟩

private theorem omit_pin (hx : X ∈ D.L) (hw : W ∈ D.L) (xw : X ⊆ W)
    {v : V} (hv : v ∈ W \ X) :
    ∃ U ∈ D.L, X ⊆ U ∧ U ⊂ W ∧ ∀ x ∈ W \ U, D.Implies x v := by
  let candidates := D.L.filter fun U ↦ X ⊆ U ∧ U ⊆ W ∧ v ∉ U
  obtain ⟨vw, vx⟩ := mem_sdiff.mp hv
  obtain ⟨U, hu, max⟩ := candidates.exists_max_image card
    ⟨X, mem_filter.mpr ⟨hx, Subset.rfl, xw, vx⟩⟩
  obtain ⟨mu, xu, uw, vu⟩ := mem_filter.mp hu
  refine ⟨U, mu, xu, ⟨uw, fun le ↦ vu (le vw)⟩, ?_⟩
  intro x xin Z hz hit
  obtain ⟨mem, lt, le⟩ := step mu hw uw hz xin hit
  by_contra miss
  refine (card_lt_card lt).not_ge (max _ (mem_filter.mpr
    ⟨mem, xu.trans lt.1, le, ?_⟩))
  intro h
  exact (mem_union.mp h).elim vu fun inter ↦ miss (mem_inter.mp inter).2

private theorem cover (hu : U ∈ D.L) (hw : W ∈ D.L) (uw : U ⊂ W) :
    ∃ B ∈ D.L, U ⊆ B ∧ B ⊂ W ∧ ∀ x ∈ W \ B, ∀ y ∈ W \ B, D.Implies x y := by
  let candidates := D.L.filter fun B ↦ U ⊆ B ∧ B ⊂ W
  obtain ⟨B, hb, max⟩ := candidates.exists_max_image card
    ⟨U, mem_filter.mpr ⟨hu, Subset.rfl, uw⟩⟩
  obtain ⟨mb, ub, bw⟩ := mem_filter.mp hb
  refine ⟨B, mb, ub, bw, ?_⟩
  intro x xin y yin Z hz hit
  obtain ⟨mem, lt, le⟩ := step mb hw bw.1 hz xin hit
  obtain ⟨yw, yb⟩ := mem_sdiff.mp yin
  by_contra miss
  refine (card_lt_card lt).not_ge (max _ (mem_filter.mpr
    ⟨mem, ub.trans lt.1, le, ?_⟩))
  intro h
  exact (mem_union.mp (h yw)).elim yb fun inter ↦ miss (mem_inter.mp inter).2

variable [Fintype I]

theorem useful (hx : X ∈ D.L) (hw : W ∈ D.L) (xw : X ⊆ W) (wy : W ⊆ Y)
    (eff : D.Effective W)
    (minimal : ∀ B ∈ D.L, X ⊆ B → B ⊂ W → ¬ D.Effective B)
    {v : V} (hv : v ∈ W \ X) : D.Useful X Y v := by
  obtain ⟨U, hu, xu, uw, force⟩ := omit_pin hx hw xw hv
  obtain ⟨B, hb, ub, bw, same⟩ := cover hu hw uw
  obtain ⟨x, xin⟩ := sdiff_nonempty.mpr bw.2
  have outside : x ∈ W \ U := mem_sdiff.mpr
    ⟨(mem_sdiff.mp xin).1, fun h ↦ (mem_sdiff.mp xin).2 (ub h)⟩
  have crit : D.Critical x :=
    ⟨B, hb, W, hw, bw.1, xin, fun y hy ↦ ⟨same x xin y hy, same y hy x xin⟩,
      fun eq ↦ minimal B hb (xu.trans ub) bw (eq.mpr eff)⟩
  exact ⟨mem_sdiff.mpr ⟨wy (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩,
    x, mem_sdiff.mpr ⟨wy (mem_sdiff.mp outside).1, fun h ↦ (mem_sdiff.mp outside).2 (xu h)⟩,
    crit, Or.inl (force x outside)⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.IntervalPins

end

/-!
# Complementing a cut system

Complement reverses intersections and unions, so the two uncrossed
choices exchange roles. Implication also reverses. Critical classes
and usefulness therefore transfer back across the reversed interval.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.IntervalPins

open Finset GroupOptimization.Positive
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V]
  {D : CutSystem I V G} {X Y Z W U : Finset V}

def reverse (D : CutSystem I V G) : CutSystem I V G where
  L := univ.filter fun U ↦ Uᶜ ∈ D.L
  ring := by
    constructor
    · intro U hu W hw
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change (U ∪ W)ᶜ ∈ D.L
      rw [compl_union]
      exact meet (mem_filter.mp hu).2 (mem_filter.mp hw).2
    intro U hu W hw
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (U ∩ W)ᶜ ∈ D.L
    rw [compl_inter]
    exact join (mem_filter.mp hu).2 (mem_filter.mp hw).2
  empty := by simp [D.full]
  full := by simp [D.empty]
  scope := D.scope
  size := D.size
  A i U := D.A i Uᶜ
  offers := fun i _ hu ↦ D.offers i _ (mem_filter.mp hu).2
  depends := by
    intro i U hu W hw eq
    apply D.depends i _ (mem_filter.mp hu).2 _ (mem_filter.mp hw).2
    ext v
    have h := Iff.of_eq (congrArg (fun R ↦ v ∈ R) eq)
    simp only [mem_inter, mem_compl] at h ⊢
    tauto
  uncross := by
    intro i U hu W hw a ha b hb
    obtain ⟨c, hc, d, hd, eq⟩ := D.uncross i _ (mem_filter.mp hu).2 _
      (mem_filter.mp hw).2 a ha b hb
    rw [compl_inter, compl_union]
    exact ⟨d, hd, c, hc, (add_comm d c).trans eq⟩

theorem mem_reverse : U ∈ (reverse D).L ↔ Uᶜ ∈ D.L := by simp [reverse]

theorem back {x y : V} (imp : (reverse D).Implies x y) : D.Implies y x := by
  intro Z hz hy
  by_contra miss
  have mem : Zᶜ ∈ (reverse D).L := mem_reverse.mpr (by simpa using hz)
  exact mem_compl.mp (imp _ mem (mem_compl.mpr miss)) hy

private theorem flip {x : V} : x ∈ Uᶜ \ Wᶜ ↔ x ∈ W \ U := by
  simp only [mem_sdiff, mem_compl, not_not, and_comm]

variable [Fintype I]

theorem critical {x : V} (crit : (reverse D).Critical x) : D.Critical x := by
  obtain ⟨U, hu, W, hw, uw, hit, same, change⟩ := crit
  refine ⟨Wᶜ, mem_reverse.mp hw, Uᶜ, mem_reverse.mp hu, compl_subset_compl.mpr uw,
    flip.mpr hit, ?_, fun eq ↦ change eq.symm⟩
  intro y hy
  obtain ⟨xy, yx⟩ := same y (flip.mp hy)
  exact ⟨back yx, back xy⟩

theorem reverse_useful {v : V} (h : (reverse D).Useful Yᶜ Xᶜ v) : D.Useful X Y v := by
  obtain ⟨hv, x, hx, crit, imp⟩ := h
  exact ⟨flip.mp hv, x, flip.mp hx, critical crit, imp.symm.imp back back⟩

theorem reverse_safe (h : D.Safe X Y Y) : (reverse D).Safe Yᶜ Xᶜ Yᶜ := by
  obtain ⟨quiet, a, ha, zero⟩ := h
  have eq : (Yᶜ)ᶜ = Y := compl_compl _
  refine ⟨show ¬ D.Effective (Yᶜ)ᶜ by rwa [eq], a,
    show D.Admits (Yᶜ)ᶜ a by rwa [eq], ?_⟩
  intro Z hz yz zx
  exact zero _ (mem_reverse.mp hz)
    (by simpa using compl_subset_compl.mpr zx)
    (by simpa using compl_subset_compl.mpr yz)

end GroupOptimization.DeltaModularIP.Shared.Packing.IntervalPins

end

/-!
# Sparsity and safe height thresholds

Thresholds are safe if all comparable cuts with the selected label
have value zero. This form works from either end of a lattice interval,
independently of how the other endpoint is chosen.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

namespace CutSystem

variable {I V G : Type} [DecidableEq V] [Fintype V] [Fintype I] [AddCommGroup G]
  (D : CutSystem I V G)

def above (h : V → ℝ) (r : ℝ) : Finset V := univ.filter fun x ↦ r ≤ h x

def Height (h : V → ℝ) (L : ℕ) : Prop :=
  (∀ t : ℝ, above h t ∈ D.L) ∧
  (∀ i, ∀ x ∈ D.scope i, ∀ y ∈ D.scope i, |h x - h y| ≤ (L : ℝ))

def Anchor (E : Finset V) : Prop :=
  E ∈ D.L ∧ ¬ D.Effective E ∧ ∃ a, D.Admits E a ∧
    ∀ Z ∈ D.L, (E ⊆ Z ∨ Z ⊆ E) → ∀ b, D.Admits Z b →
      (∑ i, (b i).1) = ∑ i, (a i).1 → (∑ i, (b i).2) = 0

end CutSystem

def SafeThresholds : Prop :=
  ∀ q L : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I],
      Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
      ∀ h : V → ℝ, D.Height h L → ∀ t : ℝ,
        ∃ s : ℝ, t ≤ s ∧ s ≤ t+B ∧ D.Anchor (CutSystem.above h s)

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Testing a comparable cut with equal-label companions

Start with one ineffective companion per group element. Replace the
first companion by the cut to be tested. The total label vanishes by
the group order and only the replacement can contribute to the value.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.SafeThresholds

open Finset

variable {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
    {q : ℕ} {D : CutSystem I V G}

theorem force (card : Fintype.card G ≤ q) (test : D.Test q)
    {Z : Finset V} (hz : Z ∈ D.L) {b : I → Tag G} (ok : D.Admits Z b)
    (X : Fin (Fintype.card G) → Finset V) (a : Fin (Fintype.card G) → I → Tag G)
    (mem : ∀ j, X j ∈ D.L) (legal : ∀ j, D.Admits (X j) (a j))
    (quiet : ∀ j, ¬ D.Effective (X j)) (apart : Pairwise (fun j k ↦ D.Apart (X j) (X k)))
    (away : ∀ j, D.Apart Z (X j))
    (same : ∀ j, ∑ i, (a j i).1 = ∑ i, (b i).1) : (∑ i, (b i).2) = 0 := by
  let Y (j : Fin (Fintype.card G)) := if j = 0 then Z else X j
  let t (j : Fin (Fintype.card G)) := if j = 0 then b else a j
  have sep : Pairwise (fun j k ↦ D.Apart (Y j) (Y k)) := by
    intro j k ne
    unfold Y
    split_ifs with hj hk hk
    · exact (ne (hj.trans hk.symm)).elim
    · exact away k
    · exact fun i hx hz ↦ away j i hz hx
    exact apart ne
  have value (j) : (∑ i, (t j i).2) = if j = 0 then ∑ i, (b i).2 else 0 := by
    unfold t
    split
    · rfl
    exact by_contra fun h ↦ quiet j ⟨a j, legal j, h⟩
  have label : (∑ j, ∑ i, (t j i).1) = 0 := by
    have eq (j) : (∑ i, (t j i).1) = ∑ i, (b i).1 := by
      unfold t
      split
      · rfl
      exact same j
    simp_rw [eq]
    rw [sum_const, card_univ, Fintype.card_fin, card_nsmul_eq_zero]
  have zero := test _ card Y t (fun j ↦ by unfold Y; split; exact hz; exact mem j)
    (fun j ↦ by unfold Y t; split; exact ok; exact legal j) sep label
  simpa [value] using zero

end GroupOptimization.DeltaModularIP.Shared.Packing.SafeThresholds

/-! # Companions on both sides of a threshold

Increasing threshold indices give decreasing cuts. If a comparable
cut contains the middle cut, higher thresholds provide companions.
For a subset of the middle cut, lower thresholds work instead.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.SafeThresholds

open Finset

variable {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
    {q : ℕ} {D : CutSystem I V G}

def Separated {R : Type} [LinearOrder R] (D : CutSystem I V G) (X : R → Finset V) : Prop :=
  ∀ j k, j < k → ∀ Z W, X j ⊆ Z → W ⊆ X k → D.Apart Z W

omit [Fintype G] [Fintype I] in
theorem Separated.apart {R : Type} [LinearOrder R] {X : R → Finset V} (sep : Separated D X) :
    Pairwise (fun j k ↦ D.Apart (X j) (X k)) := by
  intro j k ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact sep j k lt _ _ (Subset.refl _) (Subset.refl _)
  exact fun i hj hk ↦ sep k j gt _ _ (Subset.refl _) (Subset.refl _) i hk hj

def mid (q : ℕ) : Fin (2*q+1) := ⟨q, by omega⟩

theorem middle (card : Fintype.card G ≤ q) (test : D.Test q)
    (X : Fin (2*q+1) → Finset V) (a : Fin (2*q+1) → I → Tag G) (l : G)
    (mem : ∀ j, X j ∈ D.L) (legal : ∀ j, D.Admits (X j) (a j))
    (quiet : ∀ j, ¬ D.Effective (X j)) (sep : Separated D X)
    (label : ∀ j, ∑ i, (a j i).1 = l) : D.Anchor (X (mid q)) := by
  refine ⟨mem _, quiet _, _, legal (mid q), ?_⟩
  intro Z hz side b ok eq
  have companions : ∃ f : Fin (Fintype.card G) → Fin (2*q+1),
      Function.Injective f ∧ ∀ j, D.Apart Z (X (f j)) := by
    rcases side with sub | sub
    · let f (j : Fin (Fintype.card G)) : Fin (2*q+1) := ⟨q+1+j.val, by omega⟩
      refine ⟨f, ?_, fun j ↦ sep _ _ ?_ _ _ sub (Subset.refl _)⟩
      · intro j k e
        exact Fin.ext (Nat.add_left_cancel (show q+1+j.val = q+1+k.val from congrArg Fin.val e))
      change q < q+1+j.val
      omega
    let f (j : Fin (Fintype.card G)) : Fin (2*q+1) := ⟨j.val, by omega⟩
    refine ⟨f, fun _ _ e ↦ Fin.ext (congrArg (@Fin.val (2*q+1)) e), ?_⟩
    intro j i hZ hj
    exact sep (f j) (mid q) (show j.val < q by omega) _ _ (Subset.refl _) sub i hj hZ
  obtain ⟨f, inj, away⟩ := companions
  exact force card test hz ok (X ∘ f) (a ∘ f) (fun _ ↦ mem _) (fun _ ↦ legal _)
    (fun _ ↦ quiet _) (fun _ _ ne ↦ sep.apart (inj.ne ne)) away
    (fun j ↦ (label (f j)).trans (eq.trans (label _)).symm)

end GroupOptimization.DeltaModularIP.Shared.Packing.SafeThresholds

/-! # Implication closure of the admissible cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}

theorem join_mem (hx : X ∈ D.L) (hy : Y ∈ D.L) : X ∪ Y ∈ D.L :=
  D.ring.1 hx hy

theorem meet_mem (hx : X ∈ D.L) (hy : Y ∈ D.L) : X ∩ Y ∈ D.L :=
  D.ring.2 hx hy

theorem principal (D : CutSystem I V G) (x : V) :
    ∃ X ∈ D.L, x ∈ X ∧ ∀ y ∈ X, D.Implies x y := by
  let F := D.L.filter fun Z ↦ x ∈ Z
  have full : (univ : Finset V) ∈ F := mem_filter.mpr ⟨D.full, mem_univ _⟩
  obtain ⟨X, hx, least⟩ := F.exists_min_image card ⟨_, full⟩
  obtain ⟨ok, mem⟩ := mem_filter.mp hx
  refine ⟨X, ok, mem, fun y hy Y hY hy' ↦ ?_⟩
  have both : X ∩ Y ∈ F := mem_filter.mpr ⟨meet_mem ok hY, mem_inter.mpr ⟨mem,hy'⟩⟩
  have eq : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (least _ both)
  exact (mem_inter.mp (eq.symm ▸ hy : y ∈ X ∩ Y)).2

theorem closed (mon : ∀ x ∈ X, ∀ y, D.Implies x y → y ∈ X) : X ∈ D.L := by
  let F := D.L.filter fun Z ↦ Z ⊆ X
  have empty : ∅ ∈ F := mem_filter.mpr ⟨D.empty,empty_subset _⟩
  obtain ⟨Y, hy, most⟩ := F.exists_max_image card ⟨_,empty⟩
  obtain ⟨ok,sub⟩ := mem_filter.mp hy
  have eq : X = Y := by
    refine Subset.antisymm (fun x hx ↦ ?_) sub
    obtain ⟨A,ha,mem,force⟩ := principal D x
    have both : Y ∪ A ∈ F := mem_filter.mpr ⟨join_mem ok ha,
      union_subset sub (fun y h ↦ mon x hx y (force y h))⟩
    have yeq := eq_of_subset_of_card_le (subset_union_left (s₁ := Y) (s₂ := A)) (most _ both)
    rw [yeq]
    exact mem_union_right _ mem
  rwa [eq]

omit [DecidableEq V] in
theorem mem_above {r : ℝ} : x ∈ above h r ↔ r ≤ h x := by simp [above]

omit [DecidableEq V] in
theorem above_anti {r s : ℝ} (le : r ≤ s) : above h s ⊆ above h r :=
  fun _ m ↦ mem_above.mpr (le.trans (mem_above.mp m))

end GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

end

/-! # Distances and heights of a weighted family of cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable {H : Type} [Fintype H] {S : H → Finset V} {w u : H → ℝ}

omit [Fintype V] in
theorem dist_self : cutDistance S w x x = 0 := by simp [cutDistance]

omit [Fintype V] in
theorem dist_comm (x y : V) : cutDistance S w x y = cutDistance S w y x := by
  unfold cutDistance
  apply sum_congr rfl
  intro i _
  simp only [iff_comm]

omit [Fintype V] in
theorem dist_triangle (nn : ∀ i, 0 ≤ w i) (x y z : V) :
    cutDistance S w x z ≤ cutDistance S w x y + cutDistance S w y z := by
  unfold cutDistance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hx : x ∈ S i <;> by_cases hy : y ∈ S i <;> by_cases hz : z ∈ S i <;>
    simp [hx,hy,hz] <;> linarith [nn i]

omit [Fintype V] in
theorem dist_height (nn : ∀ i, 0 ≤ w i) (box : ∀ i, w i / 2 ≤ u i ∧ u i ≤ w i) (x y : V) :
    |cutHeight S u x - cutHeight S u y| ≤ cutDistance S w x y := by
  unfold cutHeight
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hu : 0 ≤ u i := by linarith [nn i, box i]
  by_cases hx : x ∈ S i <;> by_cases hy : y ∈ S i <;>
    simp [hx,hy,abs_of_nonneg hu,(box i).2]

theorem comparable (ok : ∀ i, S i ∈ D.L)
    (nn : ∀ i, 0 ≤ w i) (box : ∀ i, w i / 2 ≤ u i ∧ u i ≤ w i)
    (imp : D.Implies x y) :
    cutHeight S u x ≤ cutHeight S u y ∧
      cutDistance S w x y ≤ 2 * |cutHeight S u x - cutHeight S u y| := by
  have le : cutHeight S u x ≤ cutHeight S u y := by
    apply sum_le_sum
    intro i _
    have hu : 0 ≤ u i := by linarith [nn i, box i]
    by_cases hx : x ∈ S i
    · simp [hx,imp _ (ok i) hx]
    simp only [ite_eq_right hx]
    split <;> simp [hu]
  refine ⟨le, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le), cutHeight, cutHeight,
    ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hx : x ∈ S i
  · simp [hx, imp _ (ok i) hx]
  by_cases hy : y ∈ S i <;> simp [hx,hy]
  linarith [box i]

theorem weighted (ok : ∀ i, S i ∈ D.L) (nn : ∀ i, 0 ≤ w i) (locality : D.Local S w L)
    (box : ∀ i, w i / 2 ≤ u i ∧ u i ≤ w i) : D.Height (cutHeight S u) L := by
  refine ⟨fun t ↦ closed ?_, fun i x hx y hy ↦
    (dist_height nn box x y).trans (locality _ _ hx _ hy)⟩
  intro x hx y imp
  exact mem_above.mpr ((mem_above.mp hx).trans (comparable ok nn box imp).1)

end GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

end

/-!
# Separating the vertices which can change effectiveness

In a cover of the lattice, all vertices being switched are equivalent
under implication. Such a switch is critical if exactly one of the two
states has a nonzero attainable total value.

The parameter R in the second statement serves both as a covering
radius and as an additive distance error.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

def CriticalSpacing : Prop :=
  ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
    {q L : ℕ}, Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
      ∀ h : V → ℝ, D.Height h L → ∀ A : Finset V, (∀ x ∈ A, D.Critical x) →
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 4*((L : ℝ)+1) < |h x - h y|) → A.card ≤ 2*q

def CriticalCover : Prop :=
  ∀ q L : ℕ, ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
    ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I],
      Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
      ∀ {H : Type} [Fintype H] (S : H → Finset V) (w : H → ℝ),
        (∀ i, S i ∈ D.L) → (∀ i, 0 ≤ w i) → D.Local S w L →
        ∃ (h : V → ℝ) (A : Finset V), D.Height h L ∧ A.card ≤ 2*q ∧
          (∀ x, D.Critical x → ∃ y ∈ A, |h x - h y| ≤ R) ∧
          (∀ x y, D.Implies x y → cutDistance S w x y ≤ 2*|h x - h y|) ∧
          (∀ x y, D.Critical x → D.Critical y →
            cutDistance S w x y ≤ R + C*|h x - h y|)

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Finitely many representatives for all critical vertices

A maximal separated set covers all critical vertices. Its size is
controlled by applying the separation estimate to a subset of the
first forbidden size.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable {H : Type} [Fintype H] {S : H → Finset V} {w u : H → ℝ}
variable [Fintype I] {r : ℝ}

def Spaced (D : CutSystem I V G) (S : H → Finset V) (w : H → ℝ)
    (r : ℝ) (A : Finset V) : Prop :=
  (∀ x ∈ A, D.Critical x) ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < cutDistance S w x y

theorem net (D : CutSystem I V G) (S : H → Finset V) (w : H → ℝ) (pos : 0 < r) :
    ∃ A : Finset V, D.Spaced S w r A ∧
      ∀ x, D.Critical x → ∃ y ∈ A, cutDistance S w x y ≤ r := by
  let F := univ.filter (D.Spaced S w r)
  have empty : ∅ ∈ F := by simp [F, Spaced]
  obtain ⟨A, ha, most⟩ := F.exists_max_image card ⟨_,empty⟩
  have good := (mem_filter.mp ha).2
  refine ⟨A,good,fun x hx ↦ ?_⟩
  by_contra! far
  have out : x ∉ A := fun he ↦ by simpa [dist_self, pos.not_gt] using far x he
  have extend : insert x A ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact hx
      exact good.1 _ h
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|h <;> rcases mem_insert.mp hz with rfl|k
    · exact (ne rfl).elim
    · exact far _ k
    · rw [dist_comm]
      exact far _ h
    exact good.2 _ h _ k ne
  have bad := most _ extend
  rw [card_insert_of_notMem out] at bad
  omega

theorem bounded {q : ℕ} {C : ℝ} {A : Finset V}
    (spacing : ∀ h : V → ℝ, D.Height h L → ∀ B : Finset V, (∀ x ∈ B, D.Critical x) →
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → 4*((L : ℝ)+1) < |h x - h y|) → B.card ≤ 2*q)
    (height : ∀ B : Finset V, B.card ≤ 2*q+1 → ∃ h : V → ℝ, D.Height h L ∧
      ∀ x ∈ B, ∀ y ∈ B, cutDistance S w x y ≤ C * |h x - h y|)
    (pos : 0 < C) (sep : D.Spaced S w (C * (4*((L : ℝ)+1))) A) :
    A.card ≤ 2*q := by
  by_contra! large
  obtain ⟨B, sub, size⟩ := exists_subset_card_eq large
  obtain ⟨h,ok,far⟩ := height B size.le
  have few := spacing h ok B (fun _ hx ↦ sep.1 _ (sub hx)) (by
    intro x hx y hy ne
    exact (mul_lt_mul_iff_right₀ pos).mp
      ((sep.2 x (sub hx) y (sub hy) ne).trans_le (far x hx y hy)))
  omega

end GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

end

/-!
# Extending the height estimate to every critical vertex

The additive error includes two trips to representatives and the
corresponding change in their height difference.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable {H : Type} [Fintype H] {S : H → Finset V} {w u : H → ℝ}
variable [Fintype I] {A : Finset V} {r C : ℝ}

theorem extend_height (nn : ∀ i, 0 ≤ w i) (pos : 0 < C)
    (cover : ∀ x, D.Critical x → ∃ y ∈ A, cutDistance S w x y ≤ r)
    (lip : ∀ x y, |h x - h y| ≤ cutDistance S w x y)
    (gap : ∀ x ∈ A, ∀ y ∈ A, cutDistance S w x y ≤ C * |h x - h y|)
    (hx : D.Critical x) (hy : D.Critical y) :
    cutDistance S w x y ≤ (2*r+C*(2*r)) + C*|h x - h y| := by
  obtain ⟨a,ha,xa⟩ := cover x hx
  obtain ⟨b,hb,yb⟩ := cover y hy
  have diff : |h a - h b| ≤ 2*r + |h x - h y| := by
    have p := abs_le.mp ((lip x a).trans xa)
    have q := abs_le.mp ((lip y b).trans yb)
    have u := abs_le.mp (le_refl |h x - h y|)
    exact abs_le.mpr (by constructor <;> linarith)
  have ab := (gap a ha b hb).trans (mul_le_mul_of_nonneg_left diff pos.le)
  have by' : cutDistance S w b y ≤ r := by rw [dist_comm]; exact yb
  linarith [dist_triangle (S := S) nn x a y, dist_triangle (S := S) nn a b y]

end GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

end

/-! # Covering all critical vertices by boundedly many short height intervals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open CutSystem

theorem coverReduction :
    CriticalSpacing → CriticalCover := by
  intro spacing q L
  obtain ⟨C, pos, separate⟩ := heightSeparation (2*q+1)
  let r := C * (4*((L : ℝ)+1))
  have pr : 0 < r := by unfold r; positivity
  refine ⟨2*r + C*(2*r), C, by positivity, pos, ?_⟩
  intro G V I _ _ _ _ _ card D test H _ S w ok nn locality
  obtain ⟨A, sep, cover⟩ := net D S w pr
  have small : A.card ≤ 2*q := by
    apply bounded (L := L) (spacing card D test) _ pos sep
    intro B size
    obtain ⟨u, box, gap⟩ := separate S w nn B size
    exact ⟨_, weighted ok nn locality box, gap⟩
  obtain ⟨u, box, gap⟩ := separate S w nn A (by omega)
  refine ⟨_,A,weighted ok nn locality box, small, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,dist⟩ := cover x hx
    exact ⟨y,hy,((dist_height nn box x y).trans dist).trans (by
      linarith [mul_pos pos pr])⟩
  · exact fun _ _ imp ↦ (comparable ok nn box imp).2
  exact fun _ _ hx hy ↦ extend_height nn pos cover (dist_height nn box) gap hx hy

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Splitting along a finite chain of safe thresholds

An effective member has an effective restriction to a gap in the
chain. Within the gap, membership of each variable vertex is
unchanged. Short gaps are needed only where a critical vertex occurs.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

namespace CutSystem

variable {I V G : Type} [DecidableEq V] [Fintype V] [Fintype I] [AddCommGroup G]
  (D : CutSystem I V G)

structure Barriers (F : Finset (Finset V)) : Prop where
  empty : ∅ ∈ F
  full : univ ∈ F
  chain : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X
  safe : ∀ X ∈ F, D.Anchor X

def Gap (F : Finset (Finset V)) (X Y : Finset V) : Prop :=
  X ∈ F ∧ Y ∈ F ∧ X ⊆ Y ∧ ∀ E ∈ F, E ⊆ X ∨ Y ⊆ E

end CutSystem

def GapRestriction : Prop :=
  ∀ {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V] [Fintype I]
    (D : CutSystem I V G) (F : Finset (Finset V)), D.Barriers F →
    ∀ Z ∈ D.L, D.Effective Z →
      ∃ X Y, CutSystem.Gap F X Y ∧ ∃ U ∈ D.L, X ⊆ U ∧ U ⊆ Y ∧ D.Effective U ∧
        ∀ v ∈ Y \ X, v ∈ U ↔ v ∈ Z

def ShortGaps : Prop :=
  ∀ q L : ℕ, ∃ k : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I],
      Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
      ∀ {H : Type} [Fintype H] (S : H → Finset V) (w : H → ℝ),
        (∀ i, S i ∈ D.L) → (∀ i, 0 ≤ w i) → D.Local S w L →
        ∃ F : Finset (Finset V), F.card ≤ k ∧ D.Barriers F ∧
          ∀ X Y, CutSystem.Gap F X Y → ∀ x y, D.Useful X Y x → D.Useful X Y y →
            cutDistance S w x y ≤ B

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Place two safe thresholds around each representative

Quantitative separation on the representatives controls all critical
pairs. Overlapping windows can be kept as they are. Their endpoints
cut out a chain without any limiting argument.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable [Fintype I] {A : Finset V} {F : Finset (Finset V)} {R B C : ℝ}

def Windows (D : CutSystem I V G) (F : Finset (Finset V)) (h : V → ℝ) (r : ℝ) : Prop :=
  ∀ x, D.Critical x → ∃ s t : ℝ, above h s ∈ F ∧ above h t ∈ F ∧
    s ≤ h x ∧ h x < t ∧ t-s ≤ r

theorem barriers (F : Finset (Finset V)) (bot : ∅ ∈ F) (top : univ ∈ F)
    (all : ∀ X ∈ F, ∃ t, X = above h t ∧ D.Anchor X) : D.Barriers F := by
  refine ⟨bot, top, ?_, fun X hx ↦ (all X hx).choose_spec.2⟩
  intro X hx Y hy
  obtain ⟨s,rfl,_⟩ := all X hx
  obtain ⟨t,rfl,_⟩ := all Y hy
  exact (le_total t s).imp above_anti above_anti

theorem outer (safe : ∀ t : ℝ, ∃ s : ℝ, t ≤ s ∧ s ≤ t+B ∧ D.Anchor (above h s)) :
    (∃ t, (∅ : Finset V) = above h t ∧ D.Anchor ∅) ∧
    ∃ t, (univ : Finset V) = above h t ∧ D.Anchor univ := by
  obtain ⟨m,bot⟩ := (Set.finite_range h).bddBelow
  obtain ⟨M,top⟩ := (Set.finite_range h).bddAbove
  obtain ⟨s,hs,_,a⟩ := safe (M+1)
  obtain ⟨t,_,ht,b⟩ := safe (m-B)
  have empty : (∅ : Finset V) = above h s := by
    ext x
    have le := top (Set.mem_range_self x)
    simp [mem_above, show ¬s ≤ h x by linarith]
  have full : (univ : Finset V) = above h t := by
    ext x
    have le := bot (Set.mem_range_self x)
    simp [mem_above, show t ≤ h x by linarith]
  exact ⟨⟨s,empty,empty.symm ▸ a⟩,⟨t,full,full.symm ▸ b⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

end

/-! # A bounded chain with a short window around every critical vertex -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable [Fintype I] {A : Finset V} {F : Finset (Finset V)} {R B C : ℝ}

theorem windows (safe : ∀ t : ℝ, ∃ s : ℝ, t ≤ s ∧ s ≤ t+B ∧ D.Anchor (above h s))
    (near : ∀ x, D.Critical x → ∃ y ∈ A, |h x - h y| ≤ R) :
    ∃ F, F.card ≤ 2*A.card+2 ∧ D.Barriers F ∧ D.Windows F h (2*R+2*B+1) := by
  obtain ⟨bot,top⟩ := outer safe
  choose s low high anchor using safe
  let l y := s (h y - R - B)
  let u y := s (h y + R + 1)
  let left := A.image fun y ↦ above h (l y)
  let right := A.image fun y ↦ above h (u y)
  let F := insert ∅ (insert (univ : Finset V) (left ∪ right))
  refine ⟨F,?_,?_,?_⟩
  · have a : left.card ≤ A.card := card_image_le
    have b : right.card ≤ A.card := card_image_le
    have c := card_union_le left right
    have d := card_insert_le (univ : Finset V) (left ∪ right)
    have e := card_insert_le ∅ (insert (univ : Finset V) (left ∪ right))
    unfold F
    omega
  · refine barriers (h := h) _ (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) ?_
    intro X hx
    rcases mem_insert.mp hx with rfl|hx
    · exact bot
    rcases mem_insert.mp hx with rfl|hx
    · exact top
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact ⟨l y,rfl,anchor _⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact ⟨u y,rfl,anchor _⟩
  · intro x hx
    obtain ⟨y,hy,gap⟩ := near _ hx
    have xl := abs_le.mp gap
    refine ⟨l y, u y, ?_, ?_, ?_, ?_, ?_⟩
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem _ hy)))
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_union_right _ (mem_image_of_mem _ hy)))
    · unfold l
      linarith [high (h y - R - B)]
    · unfold u
      linarith [low (h y + R + 1)]
    unfold l u
    linarith [high (h y + R + 1), low (h y - R - B)]

end GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

end

/-! # Bounding the distance between useful pins in one gap -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ}
variable [Fintype I] {A : Finset V} {F : Finset (Finset V)} {R B C : ℝ}
variable {H : Type} [Fintype H] {S : H → Finset V} {w : H → ℝ}

theorem width (windows : D.Windows F h B) (gap : Gap F X Y)
    {z : V} (mem : z ∈ Y \ X) (crit : D.Critical z) (hx : x ∈ Y \ X) (hy : y ∈ Y \ X) :
    |h x - h y| ≤ B := by
  obtain ⟨s,t,hs,ht,lo,hi,span⟩ := windows z crit
  obtain ⟨zy,zx⟩ := mem_sdiff.mp mem
  have left : Y ⊆ above h s := (gap.2.2.2 _ hs).resolve_left
    fun sub ↦ zx (sub (mem_above.mpr lo))
  have right : above h t ⊆ X := (gap.2.2.2 _ ht).resolve_right
    fun sub ↦ hi.not_ge (mem_above.mp (sub zy))
  have each (v : V) (hv : v ∈ Y \ X) : s ≤ h v ∧ h v < t := by
    obtain ⟨vy,vx⟩ := mem_sdiff.mp hv
    exact ⟨mem_above.mp (left vy), lt_of_not_ge fun ge ↦ vx (right (mem_above.mpr ge))⟩
  exact abs_le.mpr (by constructor <;> linarith [each x hx, each y hy])

theorem diameter (windows : D.Windows F h B) (gap : Gap F X Y)
    (nn : ∀ i, 0 ≤ w i) (pos : 0 < C)
    (comp : ∀ x y, D.Implies x y → cutDistance S w x y ≤ 2*|h x - h y|)
    (far : ∀ x y, D.Critical x → D.Critical y → cutDistance S w x y ≤ R+C*|h x-h y|)
    (hx : D.Useful X Y x) (hy : D.Useful X Y y) :
    cutDistance S w x y ≤ 4*B + R + C*B := by
  obtain ⟨mx,a,ma,ca,ax⟩ := hx
  obtain ⟨my,b,mb,cb,by'⟩ := hy
  have small {u v} (mu : u ∈ Y \ X) (mv : v ∈ Y \ X)
      (p : D.Implies u v ∨ D.Implies v u) : cutDistance S w u v ≤ 2*B := by
    rcases p with p|p
    · exact (comp _ _ p).trans (by linarith [width windows gap ma ca mu mv])
    rw [dist_comm]
    exact (comp _ _ p).trans (by linarith [width windows gap ma ca mv mu])
  have xa := small mx ma ax.symm
  have ab := (far _ _ ca cb).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (width windows gap ma ca ma mb) pos.le) R)
  have by1 := small mb my by'
  linarith [dist_triangle (S := S) nn x a y, dist_triangle (S := S) nn a b y]

end GroupOptimization.DeltaModularIP.Shared.Packing.CutSystem

end

/-! # The bounded chain of safe thresholds and its useful pins -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open CutSystem

theorem gapReduction :
    CriticalCover → SafeThresholds → ShortGaps := by
  intro cover safe q L
  obtain ⟨R,C,rpos,cpos,represent⟩ := cover q L
  obtain ⟨B,bpos,choose_safe⟩ := safe q L
  let W := 2*R+2*B+1
  have : 0 < W := by unfold W; positivity
  refine ⟨2*(2*q)+2,4*W+R+C*W,by positivity,?_⟩
  intro G V I _ _ _ _ _ card D test H _ S w ok nn locality
  obtain ⟨h,A,height,small,near,comp,far⟩ := represent card D test S w ok nn locality
  obtain ⟨F,size,chain,around⟩ := windows (choose_safe card D test h height) near
  exact ⟨F, by omega, chain, fun _ _ gap _ _ hx hy ↦
    diameter around gap nn cpos comp far hx hy⟩

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Preserving a difference of values under local replacement

Where a scope sees a switch, carry both tags to the new cuts. Where
it sees no switch, choose identical tags within each pair. This keeps
the difference of the two total values unchanged.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CriticalSpacing

open Finset CutSystem
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V}

private theorem extend (hy : Y ∈ D.L) {a : I → Tag G} (ha : D.Admits X a) :
    ∃ b, D.Admits Y b ∧ ∀ i, D.A i X = D.A i Y → a i = b i := by
  have pick (i) : ∃ u ∈ D.A i Y, D.A i X = D.A i Y → a i = u := by
    by_cases eq : D.A i X = D.A i Y
    · exact ⟨a i, eq ▸ ha i, fun _ ↦ rfl⟩
    obtain ⟨u, hu⟩ := D.offers i Y hy
    exact ⟨u, hu, fun h ↦ (eq h).elim⟩
  choose b hb same using pick
  exact ⟨b, hb, same⟩

variable [Fintype I]

private theorem unequal (hx : X ∈ D.L) (hy : Y ∈ D.L)
    (crit : ¬ (D.Effective X ↔ D.Effective Y)) :
    ∃ a b, D.Admits X a ∧ D.Admits Y b ∧ (∀ i, D.A i X = D.A i Y → a i = b i) ∧
      (∑ i, (a i).2) ≠ ∑ i, (b i).2 := by
  by_cases left : D.Effective X
  · have no : ¬ D.Effective Y := fun right ↦ crit (iff_of_true left right)
    obtain ⟨a, ha, ne⟩ := left
    obtain ⟨b, hb, same⟩ := extend hy ha
    have eq : (∑ i, (b i).2) = 0 := by_contra fun nz ↦ no ⟨b, hb, nz⟩
    exact ⟨a, b, ha, hb, same, ne_of_ne_of_eq ne eq.symm⟩
  have right : D.Effective Y := by_contra fun no ↦ crit (iff_of_false left no)
  obtain ⟨b, hb, ne⟩ := right
  obtain ⟨a, ha, same⟩ := extend hx hb
  have eq : (∑ i, (a i).2) = 0 := by_contra fun nz ↦ left ⟨a, ha, nz⟩
  exact ⟨a, b, ha, hb, fun i h ↦ (same i h.symm).symm, ne_of_eq_of_ne eq ne.symm⟩

theorem retain {U W : Finset V} (hx : X ∈ D.L) (hy : Y ∈ D.L) (hu : U ∈ D.L)
    (crit : ¬ (D.Effective X ↔ D.Effective Y))
    (same : ∀ i, (D.A i X = D.A i U ∧ D.A i Y = D.A i W) ∨
      (D.A i X = D.A i Y ∧ D.A i U = D.A i W)) :
    D.Effective U ∨ D.Effective W := by
  obtain ⟨a, b, ha, hb, agree, ne⟩ := unequal hx hy crit
  have local_pair (i) : ∃ u ∈ D.A i U, ∃ w ∈ D.A i W, u.2 - w.2 = (a i).2 - (b i).2 := by
    rcases same i with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨a i, p ▸ ha i, b i, q ▸ hb i, rfl⟩
    obtain ⟨u, mem⟩ := D.offers i U hu
    exact ⟨u, mem, u, q ▸ mem, by rw [agree i p, sub_self, sub_self]⟩
  choose u memU w memW diff using local_pair
  by_contra! none
  have zu : (∑ i, (u i).2) = 0 := by_contra fun nz ↦ none.1 ⟨u, memU, nz⟩
  have zw : (∑ i, (w i).2) = 0 := by_contra fun nz ↦ none.2 ⟨w, memW, nz⟩
  have eq := sum_congr (s₁ := univ) rfl (fun i _ ↦ diff i)
  rw [sum_sub_distrib, sum_sub_distrib, zu, zw, sub_self] at eq
  exact ne (sub_eq_zero.mp eq.symm)

end GroupOptimization.DeltaModularIP.Shared.Packing.CriticalSpacing

end

/-! # Clipping a critical switch to a height window

A switched class has constant height, and each scope meeting that
class lies strictly within the window. Clipping preserves the choice
sets on such scopes. Elsewhere the two clipped patterns coincide.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CriticalSpacing

open Finset CutSystem
open scoped Classical

variable {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
  {D : CutSystem I V G} {X Y : Finset V} {x : V} {h : V → ℝ} {L : ℕ}

def clip (h : V → ℝ) (L : ℕ) (x : V) (X : Finset V) : Finset V :=
  (X ∪ above h (h x + (L + 1))) ∩ above h (h x - (L + 1))

theorem clip_mem (height : D.Height h L) (x : V) (hx : X ∈ D.L) : clip h L x X ∈ D.L :=
  meet_mem (join_mem hx (height.1 _)) (height.1 _)

private theorem agree {z : V} (near : |h z - h x| ≤ (L : ℝ)) :
    z ∈ clip h L x X ↔ z ∈ X := by
  have pair := abs_le.mp near
  have lt : ¬ h x + (L + 1 : ℝ) ≤ h z := by linarith
  have le : h x - (L + 1 : ℝ) ≤ h z := by linarith
  simp [clip, mem_above, lt, le]

private theorem equal_height (height : D.Height h L) {z : V}
    (rel : D.Implies x z ∧ D.Implies z x) : h z = h x :=
  le_antisymm
    (mem_above.mp (rel.2 _ (height.1 (h z)) (mem_above.mpr le_rfl)))
    (mem_above.mp (rel.1 _ (height.1 (h x)) (mem_above.mpr le_rfl)))

private theorem tables (height : D.Height h L) (hx : X ∈ D.L) (hy : Y ∈ D.L)
    (sub : X ⊆ Y) (rel : ∀ y ∈ Y \ X, D.Implies x y ∧ D.Implies y x) (i : I) :
    (D.A i X = D.A i (clip h L x X) ∧ D.A i Y = D.A i (clip h L x Y)) ∨
    (D.A i X = D.A i Y ∧ D.A i (clip h L x X) = D.A i (clip h L x Y)) := by
  by_cases hit : ∃ y ∈ D.scope i, y ∈ Y \ X
  · obtain ⟨y, mem, diff⟩ := hit
    have keep (Z) (hz : Z ∈ D.L) : D.A i Z = D.A i (clip h L x Z) := by
      apply D.depends i Z hz _ (clip_mem height x hz)
      ext z
      rw [mem_inter, mem_inter]
      by_cases inS : z ∈ D.scope i
      · have near := height.2 i z inS y mem
        rw [equal_height height (rel y diff)] at near
        rw [agree near]
      simp [inS]
    exact Or.inl ⟨keep _ hx, keep _ hy⟩
  have same (z) (hz : z ∈ D.scope i) : z ∈ X ↔ z ∈ Y :=
    ⟨fun h ↦ sub h, fun h ↦ by_contra fun no ↦ hit ⟨z, hz, mem_sdiff.mpr ⟨h, no⟩⟩⟩
  right
  constructor
  · apply D.depends i X hx Y hy
    ext z
    by_cases hz : z ∈ D.scope i
    · simp [hz, same z hz]
    simp [hz]
  apply D.depends i _ (clip_mem height x hx) _ (clip_mem height x hy)
  ext z
  by_cases hz : z ∈ D.scope i
  · simp [clip, hz, same z hz]
  simp [hz]

variable [Fintype I]

theorem effective_clip (height : D.Height h L) (crit : D.Critical x) :
    ∃ Z, clip h L x Z ∈ D.L ∧ D.Effective (clip h L x Z) := by
  obtain ⟨X, hx, Y, hy, sub, _, rel, diff⟩ := crit
  rcases retain hx hy (clip_mem height x hx) diff (tables height hx hy sub rel) with p|p
  · exact ⟨X, clip_mem height x hx, p⟩
  exact ⟨Y, clip_mem height x hy, p⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.CriticalSpacing

end

/-! # Only a bounded number of pairwise separated cuts can be effective -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical

theorem sparseCuts :
    ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
      {q : ℕ}, Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
      ∀ {R : Type} [Fintype R] (X : R → Finset V), (∀ r, X r ∈ D.L) →
        (∀ r, D.Effective (X r)) → Pairwise (fun r s ↦ D.Apart (X r) (X s)) →
        Fintype.card R ≤ 2*q := by
  intro G V I _ _ _ _ _ q card D test R _ X ok eff apart
  choose a ha nz using eff
  have estimate := markedTypes (fun r ↦ ∑ i, (a r i).1) (fun r ↦ ∑ i, (a r i).2)
    (fun r ↦ {r}) 1 (fun _ ↦ 1) 1 nz (by simp) (by simp) (by simp)
    (by intro r; simp) (by
      intro m hm f disj zero
      apply test m (hm.trans card) (X ∘ f) (a ∘ f) (fun i ↦ ok _) (fun i ↦ ha _) _ zero
      intro i j ne
      exact apart (by simpa using disj ne))
  have le : (Fintype.card R : ℝ) ≤ 2 * Fintype.card G := by simpa using estimate
  exact (show Fintype.card R ≤ 2 * Fintype.card G by exact_mod_cast le).trans
    (Nat.mul_le_mul_left _ card)

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-! # Selecting a threshold of nonzero value

Three integral potentials with tiny cyclic differences lie in two
consecutive levels. The upper cut at their maximum preserves all
three differences and every other cut has zero trace. Grouping tags
by this maximum gives a cut of nonzero total value.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.CornerReduction

open Finset Corner

variable {V I G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype I]

private theorem spread {x : Fin 3 → ℤ} (small : Tiny (delta x)) (i j : Fin 3) :
    x i - x j ≤ 1 := by
  have cycle : ∀ s t : Fin 3, s = t ∨ s = t - 1 ∨ t = s - 1 := by decide
  rcases cycle i j with eq | eq | eq
  · simp [eq]
  · rw [eq]
    exact (abs_le.mp (small j)).2
  rw [eq]
  have h : -1 ≤ x (i - 1) - x i := (abs_le.mp (small i)).1
  omega

private theorem level (p : V → ℤ) (c : Fin 3 → V) (small : Tiny (delta (p ∘ c))) :
    ∃ t : ℤ, ∀ u : ℤ, trace c (univ.filter (fun x ↦ u ≤ p x)) =
      if t = u then delta (p ∘ c) else 0 := by
  obtain ⟨j, _, top⟩ := univ.exists_max_image (p ∘ c) ⟨0, mem_univ _⟩
  refine ⟨p (c j), fun u ↦ ?_⟩
  funext l
  have lo (k) : p (c j) - p (c k) ≤ 1 := spread small j k
  have hi (k) : p (c k) ≤ p (c j) := top k (mem_univ _)
  have := lo l
  have := lo (l - 1)
  have := hi l
  have := hi (l - 1)
  simp only [trace, delta, bits, mem_filter, mem_univ, true_and, Function.comp_apply,
    ite_apply, Pi.zero_apply]
  split_ifs <;> omega

theorem threshold (T : I → TransferTable G) (c : I → Fin 3 → V) (p : V → ℤ) (a : I → Tag G)
    (ok : ∀ i, (T i).allow (delta (p ∘ c i)) (a i)) (nz : ∑ i, (a i).2 ≠ 0) :
    ∃ (S : Finset V) (b : I → Tag G), (∀ i, (T i).allow (trace (c i) S) (b i)) ∧
      (∑ i, (b i).2) ≠ 0 ∧ ∀ i, delta (p ∘ c i) ∈ (T i).high → trace (c i) S ∈ (T i).high := by
  choose t ht using fun i ↦ level p (c i) ((T i).small _ _ (ok i))
  have mem : ∀ i ∈ univ, t i ∈ univ.image t := fun i hi ↦ mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to mem] at nz
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero nz
  refine ⟨univ.filter (fun x ↦ u ≤ p x), fun i ↦ if t i = u then a i else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [ht]
    split
    · exact ok i
    exact (T i).zero
  · simpa [sum_filter, apply_ite Prod.snd] using hu
  intro i hi
  rw [ht]
  split
  · exact hi
  exact (T i).high.zero_mem

end GroupOptimization.DeltaModularIP.Shared.Packing.CornerReduction

/-! # Selecting many ineffective cuts of a common label

Among separated cuts at most twice the group bound are effective.
Group the remaining indices by the label of one admissible choice at
each index, then enumerate a large class in increasing order.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.SafeThresholds

open Finset
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I]
    {q : ℕ} {D : CutSystem I V G}

omit [AddCommGroup G] in
private theorem pigeonhole (card : Fintype.card G ≤ q) (S : Finset ℕ)
    (many : q * (2*q) < S.card) (g : ℕ → G) :
    ∃ l : G, 2*q + 1 ≤ (S.filter (fun j ↦ g j = l)).card := by
  by_contra! small
  apply many.not_ge
  calc
    S.card = ∑ l, ∑ _j ∈ S.filter (fun j ↦ g j = l), 1 := by
      rw [sum_fiberwise S g (fun _ ↦ (1 : ℕ))]
      simp
    _ ≤ ∑ _l : G, 2*q := by
      refine sum_le_sum fun l _ ↦ ?_
      simpa using Nat.le_of_lt_succ (small l)
    _ ≤ q * (2*q) := by simpa using Nat.mul_le_mul_right (2*q) card

def count (q : ℕ) := 2*q + q*(2*q) + 1

theorem select (card : Fintype.card G ≤ q) (test : D.Test q)
    (X : ℕ → Finset V) (mem : ∀ j, X j ∈ D.L) (sep : Pairwise (fun j k ↦ D.Apart (X j) (X k))) :
    ∃ (f : Fin (2*q+1) ↪o ℕ) (a : Fin (2*q+1) → I → Tag G) (l : G),
      (∀ j, f j < count q) ∧ (∀ j, ¬ D.Effective (X (f j))) ∧
      (∀ j, D.Admits (X (f j)) (a j)) ∧ ∀ j, ∑ i, (a j i).1 = l := by
  let R := range (count q)
  let E := R.filter (fun j ↦ D.Effective (X j))
  have small : E.card ≤ 2*q := by
    rw [← Fintype.card_coe]
    exact sparseCuts card D test (fun j : E ↦ X j) (fun _ ↦ mem _)
      (fun j ↦ (mem_filter.mp j.property).2) (fun _ _ ne ↦ sep (ne ∘ Subtype.ext))
  let S := R.filter (fun j ↦ ¬ D.Effective (X j))
  have many : q*(2*q) < S.card := by
    have h : E.card + S.card = 2*q + q*(2*q) + 1 :=
      (card_filter_add_card_filter_not _).trans (card_range _)
    omega
  choose a ha using fun (j : ℕ) (i : I) ↦ D.offers i _ (mem j)
  let g := fun j ↦ ∑ i, (a j i).1
  obtain ⟨l, large⟩ := pigeonhole card S many g
  obtain ⟨U, sub, size⟩ := exists_subset_card_eq large
  let f := U.orderEmbOfFin size
  have spec (j) : (f j ∈ R ∧ ¬ D.Effective (X (f j))) ∧ g (f j) = l := by
    have h := mem_filter.mp (sub (U.orderEmbOfFin_mem size j))
    exact ⟨mem_filter.mp h.1, h.2⟩
  exact ⟨f, a ∘ f, l, fun j ↦ mem_range.mp (spec j).1.1, fun j ↦ (spec j).1.2,
    fun j ↦ ha _, fun j ↦ (spec j).2⟩

end GroupOptimization.DeltaModularIP.Shared.Packing.SafeThresholds

/-! # Safe thresholds in every sufficiently long interval

Grid spacing greater than the height variation on each scope ensures
separation even after enlarging the lower threshold cut and shrinking
the higher one. A long sequence of ineffective cuts with a common
label thus supplies a safe middle threshold.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset CutSystem SafeThresholds

private theorem grid_separated {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V]
    {D : CutSystem I V G} {L : ℕ} {h : V → ℝ} (height : D.Height h L) (t : ℝ) :
    SafeThresholds.Separated D (fun j : ℕ ↦ above h (t + j * ((L : ℝ)+1))) := by
  intro j k lt Z W sub sup i hZ hW
  obtain ⟨_, _, y, hy, _, out⟩ := hZ
  obtain ⟨x, hx, _, _, inside, _⟩ := hW
  have lo : t + k * ((L : ℝ)+1) ≤ h x := mem_above.mp (sup inside)
  have hi : h y < t + j * ((L : ℝ)+1) := lt_of_not_ge fun e ↦ out (sub (mem_above.mpr e))
  have step : (j : ℝ)+1 ≤ k := by exact_mod_cast lt
  have gap := mul_le_mul_of_nonneg_right step (by positivity : 0 ≤ (L : ℝ)+1)
  linarith [(abs_le.mp (height.2 i x hx y hy)).2]

theorem safeThresholds : SafeThresholds := by
  intro q L
  have pos : 0 < SafeThresholds.count q := by unfold SafeThresholds.count; omega
  refine ⟨(SafeThresholds.count q : ℝ) * ((L : ℝ)+1), by positivity, ?_⟩
  intro G V I _ _ _ _ _ card D test h height t
  let r := fun j : ℕ ↦ t + j * ((L : ℝ)+1)
  let X := fun j ↦ above h (r j)
  have sep : SafeThresholds.Separated D X := grid_separated height t
  obtain ⟨f, a, l, bound, quiet, legal, label⟩ :=
    SafeThresholds.select card test X (fun j ↦ height.1 _) sep.apart
  refine ⟨r (f (mid q)), le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · exact add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (bound _).le) (by positivity)) _
  exact middle card test (X ∘ f) a l (fun _ ↦ height.1 _) legal quiet
    (fun j k lt ↦ sep _ _ (f.strictMono lt)) label

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Useful pairs in the gaps of a chain

An anchor is safe at the corresponding endpoint of every adjacent
interval. Pins chosen for such an interval lie in its variable part,
so a pair witnessing a change on a restriction witnesses the same
change on the original cut.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.StripReduction

open Finset CutSystem

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V] [Fintype I]
    {D : CutSystem I V G} {X Y : Finset V} {F : Finset (Finset V)} {k n : ℕ}

theorem safe (hx : D.Anchor X) (hy : D.Anchor Y) : D.Safe X Y X ∧ D.Safe X Y Y := by
  obtain ⟨_, nx, a, ha, left⟩ := hx
  obtain ⟨_, ny, b, hb, right⟩ := hy
  exact ⟨⟨nx, a, ha, fun Z hz lo _ ↦ left Z hz (.inl lo)⟩,
    ⟨ny, b, hb, fun Z hz _ hi ↦ right Z hz (.inr hi)⟩⟩

theorem pairs (restrict : GapRestriction) (bar : D.Barriers F) (size : F.card ≤ k)
    (pins : ∀ X Y, Gap F X Y → ∃ P : Finset V, P.card ≤ n ∧ (∀ v ∈ P, D.Useful X Y v) ∧
      ∀ Z ∈ D.L, X ⊆ Z → Z ⊆ Y → D.Effective Z → Changes P Z) :
    ∃ C : Finset (V × V), C.card ≤ k*k*(n*n) ∧
      (∀ p ∈ C, ∃ X Y, Gap F X Y ∧ D.Useful X Y p.1 ∧ D.Useful X Y p.2) ∧
      ∀ Z ∈ D.L, D.Effective Z → ∃ p ∈ C, ¬ (p.1 ∈ Z ↔ p.2 ∈ Z) := by
  classical
  choose! P small useful hit using pins
  let gaps := (F ×ˢ F).filter (fun p ↦ Gap F p.1 p.2)
  let localPairs := fun p : Finset V × Finset V ↦ P p.1 p.2 ×ˢ P p.1 p.2
  refine ⟨gaps.biUnion localPairs, ?_, ?_, ?_⟩
  · have count : gaps.card ≤ k*k := by
      refine (card_filter_le _ _).trans ?_
      rw [card_product]
      exact Nat.mul_le_mul size size
    refine (card_biUnion_le_card_mul gaps localPairs (n*n) ?_).trans (Nat.mul_le_mul_right _ count)
    intro p hp
    have h := small _ _ (mem_filter.mp hp).2
    unfold localPairs
    rw [card_product]
    exact Nat.mul_le_mul h h
  · intro p hp
    obtain ⟨⟨X, Y⟩, hg, hm⟩ := mem_biUnion.mp hp
    have gap : Gap F X Y := (mem_filter.mp hg).2
    obtain ⟨hx, hy⟩ := mem_product.mp hm
    exact ⟨X, Y, gap, useful _ _ gap _ hx, useful _ _ gap _ hy⟩
  intro Z hz eff
  obtain ⟨X, Y, gap, U, hu, lo, hi, active, agree⟩ := restrict D F bar Z hz eff
  obtain ⟨x, hx, y, hy, inside, outside⟩ := hit X Y gap U hu lo hi active
  have hg : (X, Y) ∈ gaps := mem_filter.mpr ⟨mem_product.mpr ⟨gap.1, gap.2.1⟩, gap⟩
  refine ⟨(x, y), mem_biUnion.mpr ⟨(X, Y), hg, mem_product.mpr ⟨hx, hy⟩⟩, ?_⟩
  intro same
  exact outside ((agree y (useful _ _ gap y hy).1).mpr
    (same.mp ((agree x (useful _ _ gap x hx).1).mp inside)))

end GroupOptimization.DeltaModularIP.Shared.Packing.StripReduction

/-! # Bounding cut mass by short gaps

Cover the effective cuts by the pairs of pins they separate. Each
pair costs at most the short-gap distance bound because its two pins
were chosen in a single gap.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

theorem stripReduction :
    IntervalPins → GapRestriction → ShortGaps → CutPacking := by
  classical
  intro interval restrict short q L
  obtain ⟨n, pins⟩ := interval q
  obtain ⟨k, B, pos, gaps⟩ := short q L
  obtain ⟨b, large⟩ := exists_nat_gt ((k*k*(n*n) : ℕ) * B)
  refine ⟨b, ?_⟩
  intro G V I _ _ _ _ _ card D test H _ S w mem eff nn loc
  obtain ⟨F, size, bar, near⟩ := gaps card D test S w mem nn loc
  have pick (X Y) (gap : CutSystem.Gap F X Y) :=
    let hx := bar.safe X gap.1
    let hy := bar.safe Y gap.2.1
    let safe := StripReduction.safe hx hy
    pins card D X Y hx.1 hy.1 gap.2.2.1 safe.1 safe.2
  obtain ⟨C, count, useful, hit⟩ := StripReduction.pairs restrict bar size pick
  refine (mass_of_cover nn C (fun p i ↦ ¬ (p.1 ∈ S i ↔ p.2 ∈ S i))
    (fun i ↦ hit _ (mem i) (eff i)) (B := B) ?_).trans ?_
  · intro p hp
    obtain ⟨X, Y, gap, x, y⟩ := useful p hp
    refine le_trans (le_of_eq ?_) (near X Y gap _ _ x y)
    rw [sum_filter]
    exact sum_congr rfl fun i _ ↦ by by_cases h : p.1 ∈ S i ↔ p.2 ∈ S i <;> simp [h]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) pos.le).trans large.le

end GroupOptimization.DeltaModularIP.Shared.Packing

/-!
# Restricting an effective cut to a barrier gap

Minimize the width of a barrier interval carrying an effective cut
that agrees with the original on its variable vertices. An interior
barrier has value zero, so uncrossing leaves at least one effective
side and strictly decreases the width.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset

namespace GapRestriction

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V] [Fintype I]
  {D : CutSystem I V G} {Z U M : Finset V}

/-- Each local uncrossing preserves the sum of the two values. -/
theorem split (hu : U ∈ D.L) (eff : D.Effective U) (anchor : D.Anchor M) :
    D.Effective (U ∩ M) ∨ D.Effective (U ∪ M) := by
  obtain ⟨a, ha, nz⟩ := eff
  obtain ⟨hm, quiet, b, hb, _⟩ := anchor
  have zero : (∑ i, (b i).2) = 0 := by_contra fun ne ↦ quiet ⟨b, hb, ne⟩
  choose c hc d hd eq using fun i ↦ D.uncross i U hu M hm _ (ha i) _ (hb i)
  have val (i) : (c i).2 + (d i).2 = (a i).2 + (b i).2 := congrArg Prod.snd (eq i)
  have total := sum_congr (s₁ := univ) rfl fun i _ ↦ val i
  rw [sum_add_distrib, sum_add_distrib, zero, add_zero] at total
  by_cases left : (∑ i, (c i).2) = 0
  · exact Or.inr ⟨d, hd, by omega⟩
  exact Or.inl ⟨c, hc, left⟩

def Carries (D : CutSystem I V G) (Z X Y : Finset V) : Prop :=
  ∃ U ∈ D.L, X ⊆ U ∧ U ⊆ Y ∧ D.Effective U ∧ ∀ v ∈ Y \ X, v ∈ U ↔ v ∈ Z

theorem shrink {X Y : Finset V} (h : Carries D Z X Y) (anchor : D.Anchor M)
    (xm : X ⊆ M) (my : M ⊆ Y) :
    Carries D Z X M ∨ Carries D Z M Y := by
  obtain ⟨U, hu, xu, uy, eff, agree⟩ := h
  rcases split hu eff anchor with low | high
  · refine Or.inl ⟨U ∩ M, CutSystem.meet_mem hu anchor.1, subset_inter xu xm,
      inter_subset_right, low, ?_⟩
    intro v hv
    obtain ⟨vm, vx⟩ := mem_sdiff.mp hv
    rw [mem_inter, and_iff_left vm]
    exact agree v (mem_sdiff.mpr ⟨my vm, vx⟩)
  refine Or.inr ⟨U ∪ M, CutSystem.join_mem hu anchor.1, subset_union_right,
    union_subset uy my, high, ?_⟩
  intro v hv
  obtain ⟨vy, vm⟩ := mem_sdiff.mp hv
  rw [mem_union, or_iff_left vm]
  exact agree v (mem_sdiff.mpr ⟨vy, fun vx ↦ vm (xm vx)⟩)

end GapRestriction

open GapRestriction

theorem gapRestriction : GapRestriction := by
  classical
  intro G V I _ _ _ _ D F bars Z hz eff
  let candidates := (F ×ˢ F).filter fun p ↦ Carries D Z p.1 p.2
  have initial : (∅, univ) ∈ candidates :=
    mem_filter.mpr ⟨mem_product.mpr ⟨bars.empty, bars.full⟩, Z, hz,
      empty_subset _, subset_univ _, eff, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨⟨X, Y⟩, mem, min⟩ := candidates.exists_min_image
    (fun p ↦ p.2.card - p.1.card) ⟨_, initial⟩
  obtain ⟨pair, carry⟩ := mem_filter.mp mem
  obtain ⟨hx, hy⟩ := mem_product.mp pair
  have xy : X ⊆ Y := by
    obtain ⟨_, _, xu, uy, _⟩ := carry
    exact xu.trans uy
  refine ⟨X, Y, ⟨hx, hy, xy, ?_⟩, carry⟩
  intro M hm
  by_contra! interior
  have xm : X ⊂ M := ⟨(bars.chain X hx M hm).resolve_right interior.1, interior.1⟩
  have my : M ⊂ Y := ⟨(bars.chain M hm Y hy).resolve_right interior.2, interior.2⟩
  have := card_lt_card xm
  have := card_lt_card my
  rcases shrink carry (bars.safe M hm) xm.1 my.1 with low | high
  · have le : Y.card - X.card ≤ M.card - X.card :=
      min (X, M) (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hm⟩, low⟩)
    omega
  have le : Y.card - X.card ≤ Y.card - M.card :=
    min (M, Y) (mem_filter.mpr ⟨mem_product.mpr ⟨hm, hy⟩, high⟩)
  omega

end GroupOptimization.DeltaModularIP.Shared.Packing

/-! # Bounding the number of separated critical heights

If a scope changes on two clipped cuts, it includes a vertex above
the first lower threshold and another below the second upper one.
Its bounded height spread then bounds the distance of the centers.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Packing

open Finset CutSystem CriticalSpacing

private theorem cross_bound {I V G : Type} [DecidableEq V] [Fintype V] [AddCommGroup G]
    {D : CutSystem I V G} {X Y : Finset V} {x y : V} {h : V → ℝ} {L : ℕ} {i : I}
    (height : D.Height h L) (left : Changes (D.scope i) (clip h L x X))
    (right : Changes (D.scope i) (clip h L y Y)) : h x - h y ≤ 4*((L : ℝ)+1) := by
  obtain ⟨u, su, _, _, hu, _⟩ := left
  obtain ⟨_, _, v, sv, _, hv⟩ := right
  have nn : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have low : h x - (L + 1 : ℝ) ≤ h u := mem_above.mp (mem_inter.mp hu).2
  have high : h v < h y + (L + 1 : ℝ) := by
    apply lt_of_not_ge
    intro ge
    exact hv (mem_inter.mpr ⟨mem_union_right _ (mem_above.mpr ge), mem_above.mpr (by linarith)⟩)
  linarith [(abs_le.mp (height.2 i u su v sv)).2]

theorem criticalSpacing : CriticalSpacing := by
  intro G V I _ _ _ _ _ q L card D test h height A crit gap
  choose Z ok eff using fun x : A ↦ effective_clip height (crit x.val x.property)
  let X (x : A) := clip h L x.val (Z x)
  have apart : Pairwise (fun x y ↦ D.Apart (X x) (X y)) := by
    intro x y ne i hx hy
    have sep := gap x.val x.property y.val y.property (fun eq ↦ ne (Subtype.ext eq))
    apply sep.not_ge
    rw [abs_le]
    exact ⟨by linarith [cross_bound height hy hx], cross_bound height hx hy⟩
  simpa using sparseCuts card D test X ok eff apart

end GroupOptimization.DeltaModularIP.Shared.Packing

end

/-!
# Potential differences on cographic slots

Repeat the head of a singleton to obtain a cyclic three-position list.
For an inward star, all heads coincide and cancel. An empty slot uses
only a fixed base vertex, so none of its differences contributes.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

def tension (G : Graph v a) (p : Fin v → ℤ) (l : Fin a) : ℤ :=
  p (G.head l) - p (G.tail l)

def corners (G : Graph v a) (base : Fin v) : Slot a → Fin 3 → Fin v
  | .empty => fun _ ↦ base
  | .single e => ![G.tail e, G.head e, G.head e]
  | .triple f => fun j ↦ G.tail (f j)

def occ (D : Ports I a n) (G : Graph v a) (base : Fin v) (i : I) : Finset (Fin v) :=
  univ.image (corners G base (D.slot i))

theorem mem_occ (D : Ports I a n) (G : Graph v a) (base : Fin v) (i : I) (j : Fin 3) :
    corners G base (D.slot i) j ∈ occ D G base i := mem_image_of_mem _ (mem_univ _)

variable (h : D.Valid (.cographic v G) K P)
include h

theorem connected : G.Connected := h.shape.1

theorem star (i : I) {f} (eq : D.slot i = .triple f) :
    (∀ j, G.head (f j) = G.head (f 0)) ∧
    (∀ e, G.head e = G.head (f 0) → e ∈ (D.slot i).uses) ∧
    (∀ e, G.tail e ≠ G.head (f 0)) := by
  obtain ⟨_, c, all, inward, _⟩ := h.shape.2.2 i f eq
  have hc := (inward (f 0) ⟨0, rfl⟩).1
  rw [hc]
  refine ⟨fun j ↦ (inward (f j) ⟨j, rfl⟩).1, ?_, ?_⟩
  · intro e he
    rw [eq, Slot.uses, all]
    exact Or.inr he
  · intro e he
    exact (inward e (by rw [all]; exact Or.inl he)).2 he

theorem read_tension (base : Fin v) (p : Fin v → ℤ) (i : I) (j : Fin 3) :
    D.read (tension G p) i j =
      p (corners G base (D.slot i) (j - 1)) - p (corners G base (D.slot i) j) := by
  unfold Ports.read
  cases eq : D.slot i with
  | empty => simp [Slot.trace, corners]
  | single e =>
    fin_cases j
    · rfl
    · change -(p (G.head e) - p (G.tail e)) = p (G.tail e) - p (G.head e)
      omega
    · change 0 = p (G.head e) - p (G.head e)
      omega
  | triple f =>
    simp only [Slot.trace, tension, corners, (star h i eq).1]
    omega

end GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

/-!
# Tying the center of an inward star to its first neighbor

No tail is a star center. Each center occurs in a unique slot, so we
can reset all center potentials at once without changing any reading.
For tied potentials the readings determine all edge differences.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

def Tied (D : Ports I a n) (G : Graph v a) (p : Fin v → ℤ) : Prop :=
  ∀ i f, D.slot i = .triple f → p (G.head (f 0)) = p (G.tail (f 0))

private def Move (D : Ports I a n) (G : Graph v a) (x y : Fin v) : Prop :=
  ∃ i f, D.slot i = .triple f ∧ G.head (f 0) = x ∧ G.tail (f 0) = y

variable (h : D.Valid (.cographic v G) K P)
include h

private theorem unique_slot {i j : I} {e : Fin a}
    (hi : e ∈ (D.slot i).uses) (hj : e ∈ (D.slot j).uses) : i = j :=
  by_contra fun ne ↦ Set.disjoint_left.mp (h.apart i j ne) hi hj

private theorem unique_move {x y z : Fin v} (f : Move D G x y) (g : Move D G x z) :
    y = z := by
  obtain ⟨i, u, ei, rfl, rfl⟩ := f
  obtain ⟨j, w, ej, eq, rfl⟩ := g
  have same := unique_slot h ((star h i ei).2.1 _ eq) (show w 0 ∈ (D.slot j).uses by
    rw [ej]; exact ⟨0, rfl⟩)
  subst j
  rw [Slot.triple.inj (ei.symm.trans ej)]

private theorem no_move (base : Fin v) (i : I) (j : Fin 3) (s : D.slot i ≠ .empty) :
    ¬ ∃ y, Move D G (corners G base (D.slot i) j) y := by
  rintro ⟨_, l, f, el, eq, rfl⟩
  have tail := (star h l el).2.2
  cases e : D.slot i with
  | empty => exact s e
  | triple u => rw [e] at eq; exact tail _ eq.symm
  | single a =>
    have head : G.head a ≠ G.head (f 0) := by
      intro same
      have il := unique_slot h (show a ∈ (D.slot i).uses by rw [e]; exact rfl)
        ((star h l el).2.1 _ same)
      subst l
      cases e.symm.trans el
    rw [e] at eq
    fin_cases j
    · exact tail a eq.symm
    · exact head eq.symm
    · exact head eq.symm

theorem normalize (base : Fin v) (p : Fin v → ℤ) :
    ∃ q, Tied D G q ∧ ∀ i, D.read (tension G q) i = D.read (tension G p) i := by
  classical
  let q (x : Fin v) := if u : ∃ y, Move D G x y then p u.choose else p x
  refine ⟨q, ?_, ?_⟩
  · intro i f eq
    have m : Move D G (G.head (f 0)) (G.tail (f 0)) := ⟨i, f, eq, rfl, rfl⟩
    have none : ¬ ∃ y, Move D G (G.tail (f 0)) y := by
      rintro ⟨_, l, g, el, same, _⟩
      exact (star h l el).2.2 _ same.symm
    dsimp only [q]
    rw [dite_eq_left (show ∃ y, Move D G (G.head (f 0)) y from ⟨_, m⟩), dite_eq_right none]
    exact congrArg p (unique_move h (Exists.choose_spec _) m)
  · intro i
    by_cases e : D.slot i = .empty
    · simp [Ports.read, e, Slot.trace]
    funext j
    rw [read_tension h base, read_tension h base]
    simp [q, no_move h base i _ e]

theorem constant_of_zero {p : Fin v → ℤ} (tie : Tied D G p)
    (zero : ∀ i, D.read (tension G p) i = 0) (x y : Fin v) : p x = p y := by
  have edge (l : Fin a) : p (G.head l) = p (G.tail l) := by
    obtain ⟨i, hl⟩ := h.cover l
    have read := zero i
    unfold Ports.read at read
    cases e : D.slot i with
    | empty => rw [e] at hl; exact False.elim hl
    | single u =>
      rw [e] at hl read
      obtain rfl : l = u := hl
      exact sub_eq_zero.mp (congrFun read 0)
    | triple f =>
      rw [e] at hl read
      obtain ⟨j, rfl⟩ := hl
      have z : tension G p (f 0) = 0 := sub_eq_zero.mpr (tie i f e)
      have one : tension G p (f 1) = tension G p (f 0) := sub_eq_zero.mp (congrFun read 1)
      have two : tension G p (f 2) = tension G p (f 1) := sub_eq_zero.mp (congrFun read 2)
      apply sub_eq_zero.mp
      change tension G p (f j) = 0
      fin_cases j
      · exact z
      · exact one.trans z
      · exact two.trans (one.trans z)
  have path := connected h x y
  induction path with
  | rel x y adj =>
    obtain ⟨l, _, rfl, rfl⟩ := adj
    exact (edge l).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

end GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

/-!
# Sign tests for a three-entry trace

A nonzero balanced ternary triple has a positive entry and a negative
entry. If two allowed witnesses supply those entries separately, they
are either the requested triple or two triples adding to it.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

def Balanced (t : Transfer) : Prop := t 0 + t 1 + t 2 = 0

theorem balanced_read (D : Ports I a n) (x : Fin a → ℤ) (i : I) :
    Balanced (D.read x i) := by
  unfold Balanced Ports.read
  cases D.slot i with
  | empty => simp [Slot.trace]
  | single e => simp [Slot.trace]
  | triple f =>
    change x (f 0) - x (f 2) + (x (f 1) - x (f 0)) + (x (f 2) - x (f 1)) = 0
    ring

private theorem indices {t : Transfer} (bt : Balanced t) (ht : Tiny t) (ne : t ≠ 0) :
    ∃ i j : Fin 3, i ≠ j ∧ t i = 1 ∧ t j = -1 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp ne
  change t l ≠ 0 at hl
  have h0 := abs_le.mp (ht 0)
  have h1 := abs_le.mp (ht 1)
  have h2 := abs_le.mp (ht 2)
  have some : t 0 ≠ 0 ∨ t 1 ≠ 0 ∨ t 2 ≠ 0 := by
    fin_cases l <;> simp_all
  unfold Balanced at bt
  have one : t 0 = 1 ∨ t 1 = 1 ∨ t 2 = 1 := by omega
  have neg : t 0 = -1 ∨ t 1 = -1 ∨ t 2 = -1 := by omega
  have pos : ∃ i, t i = 1 := by
    rcases one with e | e | e
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  have neg' : ∃ j, t j = -1 := by
    rcases neg with e | e | e
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  obtain ⟨i, hi⟩ := pos
  obtain ⟨j, hj⟩ := neg'
  exact ⟨i, j, by rintro rfl; omega, hi, hj⟩

private theorem pair_bounds {t : Transfer} (bt : Balanced t) (ht : Tiny t)
    {i j : Fin 3} (ne : i ≠ j) : -1 ≤ t i + t j ∧ t i + t j ≤ 1 := by
  unfold Balanced at bt
  have h0 := abs_le.mp (ht 0)
  have h1 := abs_le.mp (ht 1)
  have h2 := abs_le.mp (ht 2)
  fin_cases i <;> fin_cases j <;> simp at ne ⊢ <;> omega

private theorem agree {s t : Transfer} (bs : Balanced s) (bt : Balanced t)
    {i j : Fin 3} (ne : i ≠ j) (hi : s i = t i) (hj : s j = t j) : s = t := by
  unfold Balanced at bs bt
  funext l
  fin_cases i <;> fin_cases j <;> simp at ne hi hj <;> fin_cases l <;> simp <;> omega

/-- Coordinate signs suffice, even when some allowed roots are reversible. -/
theorem allow_of_signs (d : Display a) (h : D.Valid d K P) (i : I)
    {t : Transfer} (bt : Balanced t) (ht : Tiny t)
    (pos : ∀ j, 0 < t j → ∃ s, D.allow i s ∧ Tiny s ∧ 0 < s j)
    (neg : ∀ j, t j < 0 → ∃ s, D.allow i s ∧ Tiny s ∧ s j < 0) :
    D.allow i t := by
  by_cases zero : t = 0
  · exact zero ▸ h.zero i
  obtain ⟨j, l, ne, hj, hl⟩ := indices bt ht zero
  obtain ⟨s, hs, ts, sj⟩ := pos j (by omega)
  obtain ⟨u, hu, tu, ul⟩ := neg l (by omega)
  have balanced (x) (hx : D.allow i x) : Balanced x := by
    obtain ⟨w, rfl⟩ := h.realizes i x hx
    exact balanced_read D w i
  have bs := balanced s hs
  have bu := balanced u hu
  have s1 := abs_le.mp (ts j)
  have u1 := abs_le.mp (tu l)
  by_cases sl : s l = t l
  · exact agree bs bt ne (by omega) sl ▸ hs
  by_cases uj : u j = t j
  · exact agree bu bt ne uj (by omega) ▸ hu
  have sum : Balanced (s + u) := by
    simp only [Balanced, Pi.add_apply] at bs bu ⊢
    omega
  have sp := pair_bounds bs ts ne
  have up := pair_bounds bu tu ne
  have s2 := abs_le.mp (ts l)
  have u2 := abs_le.mp (tu j)
  have eq := agree sum bt ne (by rw [Pi.add_apply]; omega) (by rw [Pi.add_apply]; omega)
  exact eq ▸ h.add i s u hs hu

end GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

/-!
# Comparing vertices by admissible potentials

Order vertices by every tied potential with allowed tiny readings. A
monotone potential with tiny readings again has allowed readings, because
each of its strict comparisons must be witnessed with that sign. A paid
reading forces a strict increase, as otherwise negation is monotone too.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

open Finset Assembly StarRefinement Signed

variable {I : Type} {a n v K : ℕ} {D : Ports I a n} {G : Graph v a}
  {P : (Fin n → ℝ) → Prop}

def Fits (D : Ports I a n) (G : Graph v a) (p : Fin v → ℤ) : Prop :=
  Tied D G p ∧ ∀ i, D.allow i (D.read (tension G p) i) ∧ Tiny (D.read (tension G p) i)

def compares (D : Ports I a n) (G : Graph v a) (x y : Fin v) : Prop :=
  ∀ p, Fits D G p → p x ≤ p y

abbrev order (D : Ports I a n) (G : Graph v a) : Preorder (Fin v) where
  le := compares D G
  lt x y := compares D G x y ∧ ¬ compares D G y x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h g p hp := (h p hp).trans (g p hp)

def Preserves (D : Ports I a n) (G : Graph v a) (p : Fin v → ℤ) : Prop :=
  ∀ x y, compares D G x y → p x ≤ p y

variable {p : Fin v → ℤ}

theorem preserves_tied (mono : Preserves D G p) : Tied D G p := by
  intro i f eq
  exact le_antisymm (mono _ _ fun q fit ↦ (fit.1 i f eq).le)
    (mono _ _ fun q fit ↦ (fit.1 i f eq).ge)

private theorem witness (mono : Preserves D G p) {x y : Fin v} (lt : p x < p y) :
    ∃ q, Fits D G q ∧ q x < q y := by
  by_contra! rev
  exact lt.not_ge (mono y x rev)

variable (h : D.Valid (.cographic v G) K P) (base : Fin v)
include h base

theorem allow_of_mono (mono : Preserves D G p) (i : I)
    (tiny : Tiny (D.read (tension G p) i)) : D.allow i (D.read (tension G p) i) := by
  apply allow_of_signs _ h i (balanced_read _ _ _) tiny
  · intro j pos
    rw [read_tension h base, sub_pos] at pos
    obtain ⟨q, fit, lt⟩ := witness mono pos
    exact ⟨_, (fit.2 i).1, (fit.2 i).2, by rw [read_tension h base, sub_pos]; exact lt⟩
  · intro j neg
    rw [read_tension h base, sub_neg] at neg
    obtain ⟨q, fit, lt⟩ := witness mono neg
    exact ⟨_, (fit.2 i).1, (fit.2 i).2, by rw [read_tension h base, sub_neg]; exact lt⟩

theorem paid_increase (fit : Fits D G p) {i : I}
    (paid : D.Paid i (D.read (tension G p) i)) :
    ∃ x y, compares D G x y ∧ p x < p y := by
  by_contra! rev
  have mono : Preserves D G (-p) := fun x y xy ↦ neg_le_neg (rev x y xy)
  have flip : D.read (tension G (-p)) i = -D.read (tension G p) i := by
    funext j
    rw [Pi.neg_apply, read_tension h base, read_tension h base, Pi.neg_apply, Pi.neg_apply]
    omega
  apply paid.2
  rw [← flip]
  apply allow_of_mono h base mono i
  rw [flip]
  exact fun j ↦ by simpa using (fit.2 i).2 j

end GroupOptimization.DeltaModularIP.Shared.Packing.OrderPort

/-!
# Balanced matchings of directed channels

Each channel may be used once on the first side and once on the last
side. The two sets of used channels must have the same multiplicities
at their vertices. We seek a bounded set of channels meeting every
valid matching with nonzero mark.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Packing

structure Channels (C V A : Type) where
  first : A → C
  last : A → C
  vertex : C → V

def Channels.Valid {C V A : Type} (P : Channels C V A) (S : Finset A) : Prop :=
  Set.InjOn P.first S ∧ Set.InjOn P.last S ∧
    ∀ φ : V → ℤ, (∑ a ∈ S, φ (P.vertex (P.first a))) = ∑ a ∈ S, φ (P.vertex (P.last a))

end GroupOptimization.DeltaModularIP.Shared.Packing
