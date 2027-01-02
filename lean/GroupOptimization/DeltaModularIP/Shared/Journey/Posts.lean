import GroupOptimization.DeltaModularIP.Shared.Cylinder.Fold
import GroupOptimization.DeltaModularIP.Shared.Flow.TimeChoice
import GroupOptimization.DeltaModularIP.Shared.Traversal.Side

/-! # Successor assignments for disjoint paths with two prescribed ends -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

def allowed (D : Digraph V) (S T : Finset V) (x y : V) :=
  (x ∈ T ∧ y ∈ S) ∨ (x ∉ T ∧ y ∉ S ∧ (x = y ∨ D.Adj x y))

end GroupOptimization.DeltaModularIP.Shared.Journey

end

/-! # Integer potentials controlling returns to free edges -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

def fare (H : V → V → Prop) (x y : V) : ℤ := if x = y ∨ H x y then 0 else 1

def cost (H : V → V → Prop) (T : Finset V) (x y : V) : ℤ :=
  if x ∈ T then 0 else fare H x y

structure Prices (D : Digraph V) (S T : Finset V) (H : V → V → Prop)
    (σ : V → V) (a b : V → ℤ) : Prop where
  bij : Bijective σ
  ok : ∀ x, allowed D S T x (σ x)
  bound : ∀ x y, allowed D S T x y → a y - b x ≤ cost H T x y
  tight : ∀ x, a (σ x) - b x = cost H T x (σ x)

end GroupOptimization.DeltaModularIP.Shared.Journey

end

/-! # Assignment potentials and pointwise cheaper permutations -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open GroupOptimization.DeltaModularIP.Shared.Flow Finset Function

private theorem bijOnAll {V : Type} [Fintype V] {σ : V → V} :
    Set.BijOn σ (univ : Finset V) (univ : Finset V) ↔ Bijective σ := by
  rw [coe_univ,Set.bijOn_univ]

theorem price :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open DirectedPaths WallGraph Traversal in
    ∀ {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) (H : V → V → Prop),
      (∃ τ : V → V, Bijective τ ∧ ∀ x, allowed D S T x (τ x)) →
      ∃ σ a b, Prices D S T H σ a b := by
  rintro V _ D S T H ⟨τ,bij,ok⟩
  have cover : Covers (allowed D S T) univ :=
    ⟨τ,bijOnAll.mpr bij,fun x _ ↦ ok x⟩
  obtain ⟨r,s,good,best⟩ := Assignment.maximum cover (cost H T)
  obtain ⟨σ,perm,hit⟩ := Assignment.tight good best
  refine ⟨σ,s,fun x ↦ -r x,bijOnAll.mp perm,fun x ↦ (hit x (mem_univ x)).1,?_,?_⟩
  · intro x y edge
    rw [sub_neg_eq_add,add_comm]
    exact good x (mem_univ x) y (mem_univ y) edge
  intro x
  rw [sub_neg_eq_add,add_comm]
  exact (hit x (mem_univ x)).2

theorem keepPrice :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open DirectedPaths WallGraph Traversal in
    ∀ {V : Type} [Fintype V] {D : Digraph V} {S T : Finset V} {H : V → V → Prop}
      {σ τ : V → V} {a b : V → ℤ}, Prices D S T H σ a b → Bijective τ →
      (∀ x, allowed D S T x (τ x)) → (∀ x, cost H T x (τ x) ≤ cost H T x (σ x)) →
      Prices D S T H τ a b := by
  intro V _ D S T H σ τ a b prices bij ok cheaper
  have le (x) (_ : x ∈ univ) : a (τ x) ≤ a (σ x) :=
    (sub_le_sub_iff_right (b x)).mp
      (((prices.bound x _ (ok x)).trans (cheaper x)).trans_eq (prices.tight x).symm)
  have equal := (sum_eq_sum_iff_of_le le).mp
    ((Assignment.perm_sum (bijOnAll.mpr bij) a).trans
      (Assignment.perm_sum (bijOnAll.mpr prices.bij) a).symm)
  refine ⟨bij,ok,prices.bound,?_⟩
  intro x
  refine le_antisymm (prices.bound x _ (ok x)) ?_
  rw [equal x (mem_univ x),prices.tight]
  exact cheaper x

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Disjoint paths with monotone integer heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

structure Timed {D : Digraph V} (L : Linkage D n) (S T : Finset V) (H : V → V → Prop)
    (a b : V → ℤ) : Prop where
  node : ∀ x, a x ≤ b x
  jumps : ∀ x, a x < b x → L.UsesVertex x
  free : ∀ x y, x ∉ T → y ∉ S → D.Adj x y → H x y → a y ≤ b x
  step : ∀ ⦃x y⦄, L.arcGraph.Adj x y → b x ≤ a y
  paid : ∀ ⦃x y⦄, L.arcGraph.Adj x y → ¬ H x y → b x < a y

end GroupOptimization.DeltaModularIP.Shared.Journey

end

/-! # A family of disjoint walks with prescribed starting vertices -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

structure Road (a b : E → V) where
  n : ℕ
  pos : Fin (n+1) → V
  walk : Walk a b Set.univ pos

def Road.used {a b : E → V} (P : Road a b) := Set.range P.pos

structure Family (a b : E → V) (p : I → V) (Y : Set V) where
  line : I → Road a b
  start : ∀ i, (line i).pos 0 = p i
  finish : ∀ i, (line i).pos (Fin.last (line i).n) ∈ Y
  dis : Pairwise (fun i j ↦ Disjoint (line i).used (line j).used)

def Paths (a b : E → V) (p : I → V) (Y : Set V) :=
  ∃ T : I → Set V, Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
    ∀ i, whole a b (T i) ∧ p i ∈ T i ∧ meets Y (T i)

def graph (a b : E → V) : Digraph V := ⟨Adj a b Set.univ⟩

structure Heights {a b : E → V} {p : I → V} {Y : Set V} (Q : Family a b p Y)
    (H : V → V → Prop) (u v : V → ℤ) : Prop where
  node : ∀ x, u x ≤ v x
  jumps : ∀ x, u x < v x → ∃ i, x ∈ (Q.line i).used
  free : ∀ x y, x ∉ Y → y ∉ Set.range p → Adj a b Set.univ x y → H x y → u y ≤ v x
  step : ∀ i, ∀ j : Fin (Q.line i).n,
    let x := (Q.line i).pos j.castSucc
    let y := (Q.line i).pos j.succ
    v x ≤ u y ∧ (¬ H x y → v x < u y)

end GroupOptimization.DeltaModularIP.Shared.Journey

end

/-! # Bounding the number of rings straddling a common height -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

def same (R : J → Set V) (x y : V) := ∃ i, x ∈ R i ∧ y ∈ R i

structure Nest (a b : E → V) (p : I → V) (Y : Set V) (R : Fin k → Set V) : Prop where
  apart : Pairwise (fun i j ↦ Disjoint (R i) (R j))
  tied : ∀ i, whole a b (R i)
  outer : ∀ i, Disjoint (R i) (Set.range p)
  inner : ∀ i, Disjoint (R i) Y
  through : ∀ i, ∀ A, whole a b A →
    (meets (Set.range p) A ∨ ∃ j < i, meets (R j) A) →
    (meets Y A ∨ ∃ j > i, meets (R j) A) → meets (R i) A

def straddles (R : Set V) (u v : V → ℤ) (z : ℤ) :=
  (∃ x ∈ R, u x < z) ∧ ∃ y ∈ R, z ≤ v y

end GroupOptimization.DeltaModularIP.Shared.Journey

end

/-! # Each line accounts for at most one ring straddling a height -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open WallGraph
open scoped Classical

theorem straddle :
    open Finset Matrix Module Binary Function Cap Saturation in
    open DirectedPaths Traversal in
    ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V} {Y : Set V} {R : Fin k → Set V}
      {Q : Family a b p Y} {u v : V → ℤ},
      Nest a b p Y R → Heights Q (same R) u v →
      ∀ i z, straddles (R i) u v z → ∃ j, ∃ x ∈ (Q.line j).used, x ∈ R i ∧ u x < z ∧ z ≤ v x := by
  rintro E V I k a b p Y R Q u v nest heights i z ⟨⟨x,hx,low⟩,y,hy,high⟩
  by_contra miss
  have below (w : V) (hw : w ∈ R i) (lt : u w < z) : v w < z := by
    by_contra! ge
    obtain ⟨j,hj⟩ := heights.jumps w (lt.trans_le ge)
    exact miss ⟨j,w,hj,hw,lt,ge⟩
  have all : R i ⊆ {w | u w < z} := by
    apply Tied.closed (nest.tied i) _ hx low
    intro r hr lt s hs adj
    have free := heights.free r s (Set.disjoint_left.mp (nest.inner i) hr)
      (Set.disjoint_left.mp (nest.outer i) hs) adj ⟨i,hr,hs⟩
    exact free.trans_lt (below r hr lt)
  exact (below y hy (all hy)).not_ge high

theorem rising :
    open Finset Matrix Module Binary Function Cap Saturation in
    open DirectedPaths Traversal in
    ∀ {E V I : Type} {a b : E → V} {p : I → V} {Y : Set V} {Q : Family a b p Y}
      {H : V → V → Prop} {u v : V → ℤ}, Heights Q H u v →
      ∀ i, ∀ j l : Fin ((Q.line i).n+1), j < l → v ((Q.line i).pos j) ≤ u ((Q.line i).pos l) := by
  intro E V I a b p Y Q H u v heights i j l
  induction l using Fin.induction with
  | zero => exact fun h ↦ (Nat.not_lt_zero j.val h).elim
  | succ l ih =>
    intro lt
    have step := (heights.step i l).1
    by_cases eq : j = l.castSucc
    · subst j
      exact step
    have prev : j < l.castSucc :=
      lt_of_le_of_ne (show j.val ≤ l.val from Nat.le_of_lt_succ lt) eq
    exact (ih prev).trans ((heights.node _).trans step)

theorem count :
    open Finset Matrix Module Binary Function Cap Saturation in
    open DirectedPaths Traversal in
    ∀ {E V I : Type} [Fintype I] {k : ℕ} {a b : E → V} {p : I → V}
      {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
      Nest a b p Y R → Heights Q (same R) u v →
      ∀ z, {i | straddles (R i) u v z}.ncard ≤ Fintype.card I := by
  intro E V I _ k a b p Y R Q u v nest heights z
  let S := {i | straddles (R i) u v z}
  have witness (i : S) := straddle nest heights i.val z i.property
  choose j x used ring low high using witness
  have inj : Function.Injective j := by
    intro r s eq
    obtain ⟨l,hl⟩ := used r
    have mem : x s ∈ (Q.line (j r)).used := eq.symm ▸ used s
    obtain ⟨m,hm⟩ := mem
    rcases lt_trichotomy l m with lt | same | gt
    · have h := rising heights (j r) l m lt
      rw [hl,hm] at h
      exact ((low s).not_ge ((high r).trans h)).elim
    · apply Subtype.ext
      by_contra ne
      have samePoint : x r = x s := hl.symm.trans ((congrArg (Q.line (j r)).pos same).trans hm)
      exact Set.disjoint_left.mp (nest.apart ne) (ring r) (samePoint.symm ▸ ring s)
    have h := rising heights (j r) m l gt
    rw [hm,hl] at h
    exact ((low r).not_ge ((high s).trans h)).elim
  simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,S] using
    Fintype.card_le_of_injective j inj

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Visits to well separated rings occur in order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

def Proper {a b : E → V} {p : I → V} {Y : Set V} (Q : Family a b p Y)
    (R : Fin k → Set V) :=
  ∀ i j, i < j → ∀ x, ∀ l r : Fin ((Q.line x).n+1),
    (Q.line x).pos l ∈ R i → (Q.line x).pos r ∈ R j → l < r

end GroupOptimization.DeltaModularIP.Shared.Journey

end

/-! # Sampling rings with more intervening levels than paths -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

theorem orderedOf (pick : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths WallGraph Traversal in
    ∀ {E V : Type} [Fintype V] {d : ℕ} (a b : E → V) (p : Fin d → V)
      (Y : Set V) (H : V → V → Prop), Paths a b p Y →
      ∃ (Q : Family a b p Y) (u v : V → ℤ), Heights Q H u v)) (count : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths WallGraph Traversal in
    ∀ {E V I : Type} [Fintype I] {k : ℕ} {a b : E → V} {p : I → V}
      {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
      Nest a b p Y R → Heights Q (same R) u v →
      ∀ z, {i | straddles (R i) u v z}.ncard ≤ Fintype.card I)) (back : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths WallGraph Traversal in
    ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V}
      {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
      Nest a b p Y R → Heights Q (same R) u v → ∀ i j, ∀ x,
      ∀ l r : Fin ((Q.line x).n+1), l ≤ r → (Q.line x).pos l ∈ R j →
      (Q.line x).pos r ∈ R i →
      ∀ z, i < z → z < j → straddles (R z) u v (u ((Q.line x).pos l)))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths WallGraph Traversal in
    ∀ {E V : Type} [Fintype V] {k d t : ℕ} (a b : E → V) (p : Fin d → V)
      (Y : Set V) (R : Fin k → Set V), Nest a b p Y R → Paths a b p Y →
      (d+2)*t ≤ k →
      ∃ (Q : Family a b p Y) (s : Fin t ↪o Fin k), Proper Q (R ∘ s) := by
  intro E V _ k d t a b p Y R nest paths room
  obtain ⟨Q,u,v,ht⟩ := pick a b p Y (same R) paths
  let s (i : Fin t) : Fin k :=
    ⟨(d+2)*i.val,(Nat.mul_lt_mul_of_pos_left i.isLt (by omega : 0 < d+2)).trans_le room⟩
  have inc : StrictMono s := by
    intro i j lt
    exact Nat.mul_lt_mul_of_pos_left lt (by omega : 0 < d+2)
  refine ⟨Q,OrderEmbedding.ofStrictMono s inc,?_⟩
  intro i j lt x l r hl hr
  by_contra! rev
  have span : (s i).val + (d+2) ≤ (s j).val := by
    have h := Nat.mul_le_mul_left (d+2) (show i.val + 1 ≤ j.val from lt)
    rwa [Nat.mul_add,Nat.mul_one] at h
  let mid (a : Fin (d+1)) : Fin k := ⟨(s i).val + a.val + 1,by have := (s j).isLt; omega⟩
  have inj : Function.Injective mid := by
    intro a b eq
    have h := congrArg Fin.val eq
    simp only [mid] at h
    omega
  have sub : Set.range mid ⊆ {z | straddles (R z) u v (u ((Q.line x).pos r))} := by
    rintro _ ⟨a,rfl⟩
    apply back nest ht (s i) (s j) x r l rev hr hl
    · change (s i).val < (s i).val + a.val + 1
      omega
    change (s i).val + a.val + 1 < (s j).val
    omega
  have bound := (Set.ncard_le_ncard sub).trans (count nest ht _)
  rw [Set.ncard_range_of_injective inj,Nat.card_fin,Fintype.card_fin] at bound
  omega

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Partitioning ordered paths into radial branch sets -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

structure Posts {a b : E → V} {p : I → V} {Y : Set V} (Q : Family a b p Y)
    (R : Fin (h+1) → Set V) (A : Fin (h+1) → I → Set V) : Prop where
  start : ∀ i, p i ∈ A 0 i
  subset : ∀ j i, A j i ⊆ (Q.line i).used
  visits : ∀ j i, R j ∩ (Q.line i).used ⊆ A j i
  live : ∀ j i, (A j i).Nonempty
  tied : ∀ j i, whole a b (A j i)
  apart : ∀ i, Pairwise (fun j k ↦ Disjoint (A j i) (A k i))
  step : ∀ j : Fin h, ∀ i, ∃ x ∈ A j.castSucc i, ∃ y ∈ A j.succ i,
    Adj a b Set.univ x y

open PairRepair

structure Links {a b : E → V} {p : Fin (d+1) → V} {Y : Set V} (Q : Family a b p Y)
    (R : Set V) (C : Fin (d+1) → Set V) : Prop where
  onRing : ∀ i, C i ⊆ R
  tied : ∀ i, whole a b (C i)
  dis : Pairwise (fun i j ↦ Disjoint (C i) (C j))
  first : ∀ i, meets (Q.line i).used (C i)
  last : ∀ i, ∃ x ∈ C i, ∃ y ∈ R ∩ (Q.line (after d i)).used, Adj a b Set.univ x y
  avoid : ∀ i j, i ≠ j → Disjoint (C i) (Q.line j).used

end GroupOptimization.DeltaModularIP.Shared.Journey

end

/-! # Cutting the roads after their last visits to successive rings -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open WallGraph

theorem radial :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths Traversal in
    ∀ {E V I : Type} {h : ℕ} {a b : E → V} {p : I → V}
      {Y : Set V} (Q : Family a b p Y) (R : Fin (h+1) → Set V),
      (∀ i j, meets (R j) (Q.line i).used) → Proper Q R →
      ∃ A, Posts Q R A := by
  intro E V I h a b p Y Q R meet proper
  have finalVisit (i : I) (j : Fin (h+1)) :
      ∃ l, (Q.line i).pos l ∈ R j ∧ ∀ k, (Q.line i).pos k ∈ R j → k ≤ l := by
    obtain ⟨_,mem,k,rfl⟩ := meet i j
    exact Set.exists_max_image {l | (Q.line i).pos l ∈ R j} id (Set.toFinite _) ⟨k,mem⟩
  choose last hit upper using finalVisit
  have ordered (i : I) : StrictMono (last i) :=
    fun j k lt ↦ proper j k lt i _ _ (hit i j) (hit i k)
  let edge (i : I) (j : Fin h) : Fin (Q.line i).n :=
    ⟨(last i j.castSucc).val,by
      have lt := ordered i (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      omega⟩
  have index (i : I) (j : Fin h) : (edge i j).castSucc = last i j.castSucc := rfl
  let first (i : I) : Fin (h+1) → Fin ((Q.line i).n+1) :=
    Fin.cases 0 (fun j ↦ (edge i j).succ)
  have next (i : I) (j : Fin h) : first i j.succ = (edge i j).succ := Fin.cases_succ ..
  have lower (i : I) (j : Fin (h+1)) (k) (mem : (Q.line i).pos k ∈ R j) :
      first i j ≤ k := by
    cases j using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ j =>
      rw [next]
      exact Nat.succ_le_of_lt (proper j.castSucc j.succ Fin.castSucc_lt_succ
        i _ _ (hit i j.castSucc) mem)
  have interval (i : I) (j : Fin (h+1)) := lower i j _ (hit i j)
  have gap (i : I) (j k : Fin (h+1)) (lt : j < k) : last i j < first i k := by
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero j lt).elim
    | succ k =>
      rw [next]
      have prev : j ≤ k.castSucc := Nat.le_of_lt_succ lt
      have lt : (edge i k).castSucc < (edge i k).succ := Fin.castSucc_lt_succ
      exact ((ordered i).monotone prev).trans_lt lt
  let A (j : Fin (h+1)) (i : I) := (Q.line i).pos '' Set.Icc (first i j) (last i j)
  have atLast (j : Fin (h+1)) (i : I) : (Q.line i).pos (last i j) ∈ A j i :=
    ⟨_,⟨interval i j,le_rfl⟩,rfl⟩
  refine ⟨A,?_,?_,?_,fun j i ↦ ⟨_,atLast j i⟩,?_,?_,?_⟩
  · intro i
    exact ⟨0,⟨le_rfl,Fin.zero_le _⟩,Q.start i⟩
  · rintro j i _ ⟨k,_,rfl⟩
    exact ⟨k,rfl⟩
  · rintro j i _ ⟨mem,k,rfl⟩
    exact ⟨k,⟨lower i j k mem,upper i j k mem⟩,rfl⟩
  · intro j i
    exact traceWalk a b Set.univ _ _ (Q.line i).walk _ _ (interval i j)
  · intro i j k ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨l,hl,rfl⟩ ⟨r,hr,eq⟩
    obtain rfl := (Q.line i).walk.1 eq
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (gap i j k lt).not_ge (hr.1.trans hl.2)
    exact (gap i k j gt).not_ge (hl.1.trans hr.2)
  intro j i
  refine ⟨_,atLast j.castSucc i,_,⟨first i j.succ,⟨le_rfl,interval i j.succ⟩,rfl⟩,?_⟩
  rw [next,← index]
  exact (Q.line i).walk.2 (edge i j)

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Following the allowed steps of a successor permutation -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open DirectedPaths
open scoped Classical

theorem follow :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal in
    ∀ {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) (n : ℕ) (σ : V → V),
      S.card = n → T.card = n → Bijective σ → (∀ x, allowed D S T x (σ x)) →
      ∃ L : Linkage D n, L.starts = S ∧ L.ends = T ∧
        ∀ ⦃x y⦄, L.arcGraph.Adj x y → x ∉ T ∧ y ∉ S ∧ σ x = y := by
  intro V _ D S T n σ starts ends bij perm
  subst n
  let H : Digraph V := ⟨fun x y ↦ D.Adj x y ∧ x ∉ T ∧ y ∉ S ∧ σ x = y⟩
  have step (x : V) (hx : x ∉ T) : σ x ∉ S ∧ (x = σ x ∨ D.Adj x (σ x)) :=
    ((perm x).resolve_left (fun h ↦ hx h.1)).2
  have joins : ∃ L : Linkage H S.card, L.starts ⊆ S ∧ L.ends ⊆ T := by
    apply Flow.ExtractPorts.linkage σ (fun _ _ _ _ eq ↦ bij.1 eq)
      (fun x hx ↦ (step x hx).1)
    intro x hx
    obtain ⟨miss,fixed | arc⟩ := step x hx
    · exact Or.inl fixed
    exact Or.inr ⟨arc,hx,miss,rfl⟩
  obtain ⟨L,left,right,sub⟩ :=
    Flow.ExtractPorts.lift (D := D) joins ends.le (fun _ _ h ↦ h.1)
  exact ⟨L,left,right,fun _ _ arc ↦ (sub arc).2⟩

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Rerouting a linkage along tight arcs -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open DirectedPaths
open scoped Classical

theorem rerouteOf (permute : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal in
    ∀ {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) (n : ℕ)
      (L : Linkage D n), L.starts = S → L.ends = T →
      ∃ τ : V → V, Bijective τ ∧ (∀ x, allowed D S T x (τ x)) ∧
        (∀ x ∉ T, x = τ x ∨ L.arcGraph.Adj x (τ x)) ∧
        ∀ x, ¬ L.UsesVertex x → τ x = x)) (price : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal in
    ∀ {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) (H : V → V → Prop),
      (∃ τ : V → V, Bijective τ ∧ ∀ x, allowed D S T x (τ x)) →
      ∃ σ a b, Prices D S T H σ a b)) (keepPrice : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal in
    ∀ {V : Type} [Fintype V] {D : Digraph V} {S T : Finset V} {H : V → V → Prop}
      {σ τ : V → V} {a b : V → ℤ}, Prices D S T H σ a b → Bijective τ →
      (∀ x, allowed D S T x (τ x)) → (∀ x, cost H T x (τ x) ≤ cost H T x (σ x)) →
      Prices D S T H τ a b)) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal in
    ∀ {V : Type} [Fintype V] {n : ℕ} (D : Digraph V) (S T : Finset V) (H : V → V → Prop)
      (L : Linkage D n), L.starts = S → L.ends = T →
        ∃ (Q : Linkage D n) (a b : V → ℤ), Q.starts = S ∧ Q.ends = T ∧ Timed Q S T H a b := by
  intro V _ n D S T H L start finish
  have sc : S.card = n := start ▸ Flow.LinkCover.starts_card L
  have tc : T.card = n := finish ▸ Flow.LooseCover.ends_card L
  obtain ⟨ρ,bij,ok,_⟩ := permute D S T n L start finish
  obtain ⟨σ,a,b,h⟩ := price D S T H ⟨ρ,bij,ok⟩
  obtain ⟨Q,left,right,arc⟩ := follow D S T n σ sc tc h.bij h.ok
  obtain ⟨τ,perm,valid,used,fixed⟩ := permute D S T n Q left right
  have again : Prices D S T H τ a b := by
    apply keepPrice h perm valid
    intro x
    by_cases ht : x ∈ T
    · simp [cost,ht]
    rcases used x ht with eq | edge
    · rw [← eq]
      simp [cost,ht,fare]
      split <;> omega
    rw [(arc edge).2.2]
  let u (x : V) := if x ∈ S then b x else a x
  let v (x : V) := if x ∈ T then u x else b x
  have along (x y : V) (edge : Q.arcGraph.Adj x y) :
      u y - v x = fare H x y := by
    obtain ⟨ht,hs,eq⟩ := arc edge
    have tight := h.tight x
    rw [eq] at tight
    simpa only [u,v,cost,ite_eq_right ht,ite_eq_right hs] using tight
  refine ⟨Q,u,v,left,right,?_,?_,?_,?_,?_⟩
  · intro x
    by_cases ht : x ∈ T
    · simp [v,ht]
    by_cases hs : x ∈ S
    · simp [v,u,ht,hs]
    have bound := h.bound x x (Or.inr ⟨ht,hs,Or.inl rfl⟩)
    simpa [v,u,ht,hs,cost,fare,sub_nonpos] using bound
  · intro x jump
    by_contra miss
    have tight := again.tight x
    rw [fixed x miss] at tight
    have same : a x = b x := sub_eq_zero.mp (by simpa [cost,fare] using tight)
    simp [v,u,same] at jump
  · intro x y ht hs edge free
    have bound := h.bound x y (Or.inr ⟨ht,hs,Or.inr edge⟩)
    simpa [v,u,ht,hs,cost,fare,free,sub_nonpos] using bound
  · intro x y edge
    apply sub_nonneg.mp
    rw [along x y edge,fare]
    split <;> omega
  intro x y edge paid
  apply sub_pos.mp
  rw [along x y edge]
  simp [fare,(Flow.LinkCover.next_of_arc edge).2,paid]

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Reading the roads and heights of a timed linkage -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Function DirectedPaths Flow.LinkCover
open scoped Classical

variable {E V : Type} {d : ℕ} {a b : E → V}

private theorem indexed (L : Linkage (graph a b) d) (i : Fin d) :
    ∃ P : Road a b, P.pos 0 = (L.paths i).start ∧
      P.pos (Fin.last P.n) = (L.paths i).finish ∧
      (∀ x, x ∈ P.used ↔ x ∈ (L.paths i).verts) ∧
      ∀ j : Fin P.n, L.arcGraph.Adj (P.pos j.castSucc) (P.pos j.succ) := by
  let n := (L.paths i).verts.length - 1
  have pos := List.length_pos_iff.mpr (L.paths i).nonempty
  have len : (L.paths i).verts.length = n+1 := by unfold n; omega
  let f (t : Fin (n+1)) := (L.paths i).verts[t.val]'(by omega)
  have inj : Injective f := fun _ _ eq ↦ Fin.ext ((L.paths i).nodup.getElem_inj_iff.mp eq)
  have step (j : Fin n) : Next L (f j.castSucc) (f j.succ) :=
    .inr ⟨i,j.val,by omega,rfl,rfl⟩
  have diff (j : Fin n) : f j.castSucc ≠ f j.succ := inj.ne Fin.castSucc_lt_succ.ne
  refine ⟨⟨n,f,inj,fun j ↦ (step j).adj.resolve_left (diff j)⟩,
    List.getElem_zero pos,?_,?_,fun j ↦ (step j).arc.resolve_left (diff j)⟩
  · exact (List.getLast_eq_getElem (L.paths i).nonempty).symm
  · intro x
    constructor
    · rintro ⟨t,rfl⟩
      exact List.getElem_mem _
    · intro mem
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
      exact ⟨⟨j,by change j < n+1; omega⟩,rfl⟩

private theorem order (L : Linkage (graph a b) d) (p : Fin d → V)
    (starts : (L.starts : Set V) = Set.range p) :
    ∃ e : Equiv.Perm (Fin d), ∀ i, (L.paths (e i)).start = p i := by
  have hit (i) : (L.paths i).start ∈ Set.range p := by
    rw [← starts]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  choose r hr using hit
  have inj : Injective r := by
    intro i j eq
    have same : (L.paths i).start = (L.paths j).start :=
      (hr i).symm.trans ((congrArg p eq).trans (hr j))
    by_contra ne
    exact L.disjoint ne (show (L.paths i).start ∈ (L.paths i).verts from List.head_mem _)
      (same.symm ▸ (show (L.paths j).start ∈ (L.paths j).verts from List.head_mem _))
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm, fun i ↦ (hr (e.symm i)).symm.trans ?_⟩
  exact congrArg p (e.apply_symm_apply i)

theorem ofLinkage :
    open Matrix Module Binary Cap Saturation in
    open WallGraph Traversal in
    ∀ {E V : Type} {d : ℕ} (a b : E → V) (p : Fin d → V) (Y : Set V)
      (L : Linkage (graph a b) d) (H : V → V → Prop) (u v : V → ℤ),
      (L.starts : Set V) = Set.range p → (L.ends : Set V) ⊆ Y →
      Timed L L.starts L.ends H u v →
      ∃ Q : Family a b p Y, Heights Q H u v := by
  intro E V d a b p Y L H u v starts ends time
  obtain ⟨e,he⟩ := order L p starts
  choose P first last used arc using indexed L
  let Q : Family a b p Y := {
    line := P ∘ e
    start := fun i ↦ (first _).trans (he i)
    finish := fun i ↦ ends (mem_image.mpr ⟨e i,mem_univ _,(last _).symm⟩)
    dis := by
      intro i j ne
      exact Set.disjoint_left.mpr fun x hx hy ↦
        L.disjoint (e.injective.ne ne) ((used _ x).mp hx) ((used _ x).mp hy) }
  refine ⟨Q,time.node,?_,?_,?_⟩
  · intro x lt
    obtain ⟨j,hj⟩ := time.jumps x lt
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i,(used _ x).mpr hj⟩
  · intro x y hx hy
    rw [← starts] at hy
    exact time.free x y (fun h ↦ hx (ends h)) hy
  · intro i j
    exact ⟨time.step (arc (e i) j),time.paid (arc (e i) j)⟩

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Height growth between distinct rings and straddling on a return -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open WallGraph Traversal

private theorem nondecreasing (rising : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths in
    ∀ {E V I : Type} {a b : E → V} {p : I → V} {Y : Set V} {Q : Family a b p Y}
      {H : V → V → Prop} {u v : V → ℤ}, Heights Q H u v →
      ∀ i, ∀ j l : Fin ((Q.line i).n+1), j < l → v ((Q.line i).pos j) ≤ u ((Q.line i).pos l))) {E V I : Type} {a b : E → V}
    {p : I → V} {Y : Set V} {Q : Family a b p Y} {H : V → V → Prop} {u v : V → ℤ}
    (height : Heights Q H u v) (x : I) : Monotone (u ∘ (Q.line x).pos) := by
  intro i j le
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (height.node _).trans (rising height x i j lt)

theorem paidOf (rising : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths in
    ∀ {E V I : Type} {a b : E → V} {p : I → V} {Y : Set V} {Q : Family a b p Y}
      {H : V → V → Prop} {u v : V → ℤ}, Heights Q H u v →
      ∀ i, ∀ j l : Fin ((Q.line i).n+1), j < l → v ((Q.line i).pos j) ≤ u ((Q.line i).pos l))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths in
    ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V}
      {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
      Nest a b p Y R → Heights Q (same R) u v → ∀ i j, ∀ x,
      ∀ l r : Fin ((Q.line x).n+1), l ≤ r → (Q.line x).pos l ∈ R i →
      (Q.line x).pos r ∈ R j → i ≠ j → u ((Q.line x).pos l) < u ((Q.line x).pos r) := by
  intro E V I k a b p Y R Q u v nest height i j x l r lr li rj ne
  by_contra no
  have mono := nondecreasing rising height x
  have stay (s : Fin ((Q.line x).n+1)) (ls : l ≤ s) (sr : s ≤ r) :
      (Q.line x).pos s ∈ R i := by
    induction s using Fin.induction with
    | zero =>
      rwa [← show l = 0 from le_antisymm ls (Fin.zero_le _)]
    | succ s ih =>
      by_cases eq : l = s.succ
      · rwa [← eq]
      have prev : l ≤ s.castSucc := by
        have h := Fin.lt_def.mp (lt_of_le_of_ne ls eq)
        rw [Fin.val_succ] at h
        exact Fin.le_def.mpr (Nat.le_of_lt_succ h)
      have old := ih prev (Fin.castSucc_lt_succ.le.trans sr)
      have shared : same R ((Q.line x).pos s.castSucc) ((Q.line x).pos s.succ) := by
        by_contra diff
        exact no (((mono prev).trans (height.node _)).trans_lt
          (((height.step x s).2 diff).trans_le (mono sr)))
      obtain ⟨t,ht,hs⟩ := shared
      have eqt : i = t := by_contra fun it ↦ Set.disjoint_left.mp (nest.apart it) old ht
      exact eqt.symm ▸ hs
  exact Set.disjoint_left.mp (nest.apart ne) (stay r lr le_rfl) rj

theorem returnOf (paid : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths in
    ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V}
      {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
      Nest a b p Y R → Heights Q (same R) u v → ∀ i j, ∀ x,
      ∀ l r : Fin ((Q.line x).n+1), l ≤ r → (Q.line x).pos l ∈ R i →
      (Q.line x).pos r ∈ R j → i ≠ j → u ((Q.line x).pos l) < u ((Q.line x).pos r))) (rising : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths in
    ∀ {E V I : Type} {a b : E → V} {p : I → V} {Y : Set V} {Q : Family a b p Y}
      {H : V → V → Prop} {u v : V → ℤ}, Heights Q H u v →
      ∀ i, ∀ j l : Fin ((Q.line i).n+1), j < l → v ((Q.line i).pos j) ≤ u ((Q.line i).pos l))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths in
    ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V}
      {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
      Nest a b p Y R → Heights Q (same R) u v → ∀ i j, ∀ x,
      ∀ l r : Fin ((Q.line x).n+1), l ≤ r → (Q.line x).pos l ∈ R j →
      (Q.line x).pos r ∈ R i →
      ∀ z, i < z → z < j → straddles (R z) u v (u ((Q.line x).pos l)) := by
  intro E V I k a b p Y R Q u v nest height i j x l r lr lj ri z iz zj
  have walk := (Q.line x).walk
  have left := traceWalk a b Set.univ _ _ walk 0 l (Fin.zero_le _)
  have right := traceWalk a b Set.univ _ _ walk l r lr
  obtain ⟨_,early,s,hs,rfl⟩ := nest.through z _ left
    (.inl ⟨p x, Set.mem_range_self x, 0, ⟨le_rfl,Fin.zero_le _⟩, Q.start x⟩)
    (.inr ⟨j,zj,_,lj,l,⟨Fin.zero_le _,le_rfl⟩,rfl⟩)
  obtain ⟨_,late,t,ht,rfl⟩ := nest.through z _ right
    (.inr ⟨i,iz,_,ri,r,⟨lr,le_rfl⟩,rfl⟩)
    (.inr ⟨j,zj,_,lj,l,⟨le_rfl,lr⟩,rfl⟩)
  exact ⟨⟨_,early,paid nest height z j x s l hs.2 early lj zj.ne⟩,
    ⟨_,late,((nondecreasing rising height x) ht.1).trans (height.node _)⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Closing the successor map of a linkage to a permutation -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset DirectedPaths Flow.LinkCover
open scoped Classical

theorem permute :
    open Matrix Module Binary Function Cap Saturation in
    open WallGraph Traversal in
    ∀ {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) (n : ℕ)
      (L : Linkage D n), L.starts = S → L.ends = T →
      ∃ τ : V → V, Bijective τ ∧ (∀ x, allowed D S T x (τ x)) ∧
        (∀ x ∉ T, x = τ x ∨ L.arcGraph.Adj x (τ x)) ∧
        ∀ x, ¬ L.UsesVertex x → τ x = x := by
  intro V _ D S T n L starts ends
  subst S T
  have size : Fintype.card ↥L.ends = Fintype.card ↥L.starts := by
    rw [Fintype.card_coe, Fintype.card_coe, Flow.LooseCover.ends_card, starts_card]
  let close := Fintype.equivOfCardEq size
  let τ : V → V := fun x ↦ if hx : x ∈ L.ends then
    (close ⟨x,hx⟩).val else (successor L x hx).choose
  have step (x) (hx : x ∉ L.ends) : Next L x (τ x) := by
    simp only [τ, dite_eq_right hx]
    exact (successor L x hx).choose_spec
  have back (x) (hx : x ∈ L.ends) : τ x = (close ⟨x,hx⟩).val := by
    simp only [τ, dite_eq_left hx]
  have target (x) (hx : x ∈ L.ends) : τ x ∈ L.starts := by
    rw [back x hx]
    exact (close ⟨x,hx⟩).property
  refine ⟨τ, Finite.injective_iff_bijective.mp ?_, ?_, fun x hx ↦ (step x hx).arc, ?_⟩
  · intro x y eq
    by_cases hx : x ∈ L.ends <;> by_cases hy : y ∈ L.ends
    · rw [back x hx, back y hy] at eq
      exact congrArg Subtype.val (close.injective (Subtype.ext eq))
    · exact ((step y hy).not_start (eq ▸ target x hx)).elim
    · exact ((step x hx).not_start (eq.symm ▸ target y hy)).elim
    · exact (step x hx).injective (eq.symm ▸ step y hy)
  · intro x
    by_cases hx : x ∈ L.ends
    · exact .inl ⟨hx,target x hx⟩
    · exact .inr ⟨hx,(step x hx).not_start,(step x hx).adj⟩
  · intro x miss
    have off : x ∉ L.ends := by
      intro hit
      obtain ⟨i,_,rfl⟩ := mem_image.mp hit
      exact miss ⟨i,List.getLast_mem _⟩
    rcases step x off with h | ⟨i,k,hk,eq,_⟩
    · exact h.1.symm
    · exact (miss ⟨i,eq.symm ▸ List.getElem_mem (by omega)⟩).elim

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # From disjoint connected sets to a linkage with all prescribed starts -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open DirectedPaths Finset WallGraph
open scoped Classical

theorem toLinkage :
    open Matrix Module Binary Function Cap Saturation in
    open Traversal in
    ∀ {E V : Type} [Fintype V] {d : ℕ} (a b : E → V) (p : Fin d → V) (Y : Set V),
      Paths a b p Y → ∃ L : Linkage (graph a b) d,
        (L.starts : Set V) = Set.range p ∧ (L.ends : Set V) ⊆ Y := by
  rintro E V _ d a b p Y ⟨T,dis,paths⟩
  rcases linkage_or_barrier (graph a b) (Set.range p).toFinset Y.toFinset d with
    ⟨L,start,stop⟩ | ⟨P,C,start,stop,_,step,small⟩
  · have size : (Set.range p).toFinset.card ≤ d := by
      have eq : (Set.range p).toFinset = univ.image p := by
        ext x
        simp
      rw [eq]
      exact card_image_le.trans (by simp)
    have all := eq_of_subset_of_card_le start (size.trans L.card_starts.ge)
    refine ⟨L,by rw [all,Set.coe_toFinset],?_⟩
    exact fun _ hx ↦ Set.mem_toFinset.mp (stop hx)
  have hit (i : Fin d) : ∃ x ∈ C \ P, x ∈ T i := by
    obtain ⟨conn,first,y,hy,last⟩ := paths i
    by_contra miss
    have push {x} (hx : x ∈ T i) (mem : x ∈ C) : x ∈ P :=
      by_contra fun off ↦ miss ⟨x,mem_sdiff.mpr ⟨mem,off⟩,hx⟩
    have cover := Tied.closed conn (P : Set V) first
      (push first (start (Set.mem_toFinset.mpr (Set.mem_range_self i))))
      (fun u _ hu v hv edge ↦ push hv (step u hu v edge))
    exact disjoint_left.mp stop (cover last) (Set.mem_toFinset.mpr hy)
  choose x hx used using hit
  have inj : Function.Injective (fun i ↦ (⟨x i,hx i⟩ : ↥(C \ P))) := by
    intro i j eq
    have same : x i = x j := congrArg Subtype.val eq
    exact by_contra fun ne ↦ Set.disjoint_left.mp (dis ne) (used i) (same.symm ▸ used j)
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at le
  exact (small.not_ge le).elim

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Choosing a family with integer heights -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem reroute :
    open DirectedPaths WallGraph Traversal in
    ∀ {V : Type} [Fintype V] {n : ℕ} (D : Digraph V) (S T : Finset V) (H : V → V → Prop)
      (L : Linkage D n), L.starts = S → L.ends = T →
        ∃ (Q : Linkage D n) (a b : V → ℤ), Q.starts = S ∧ Q.ends = T ∧ Timed Q S T H a b := rerouteOf permute price keepPrice

theorem choose :
    open DirectedPaths WallGraph Traversal in
    ∀ {E V : Type} [Fintype V] {d : ℕ} (a b : E → V) (p : Fin d → V)
      (Y : Set V) (H : V → V → Prop), Paths a b p Y →
      ∃ (Q : Family a b p Y) (u v : V → ℤ), Heights Q H u v := by
  intro E V _ d a b p Y H paths
  obtain ⟨L,start,finish⟩ := toLinkage a b p Y paths
  obtain ⟨Q,u,v,left,right,times⟩ := reroute (graph a b) L.starts L.ends H L rfl rfl
  rw [← left,← right] at times
  obtain ⟨B,hB⟩ := ofLinkage a b p Y Q H u v (by rwa [left]) (by rwa [right]) times
  exact ⟨B,u,v,hB⟩

end GroupOptimization.DeltaModularIP.Shared.Journey

end

/-! # Assembling the radial posts and ring segments into a cylinder model -/

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open WallGraph

theorem assemble :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open DirectedPaths Traversal in
    open PairRepair in
    ∀ {E V : Type} {h d : ℕ} {a b : E → V} {p : Fin (d+1) → V}
      {Y : Set V} (Q : Family a b p Y) (R : Fin (h+1) → Set V)
      (A C : Fin (h+1) → Fin (d+1) → Set V),
      Posts Q R A → Pairwise (fun j k ↦ Disjoint (R j) (R k)) →
      (∀ j, Links Q (R j) (C j)) →
      ∃ B : Cylinder.Site d h → Set V, Model a b Set.univ Cylinder.origin Cylinder.dest B ∧
        ∀ i, p i ∈ B (Cylinder.contacts h i) := by
  intro E V h d a b p Y Q R A C posts dis links
  let B : Cylinder.Site d h → Set V := fun v ↦ A v.1 v.2 ∪ C v.1 v.2
  have unique {j k i l x} (ha : x ∈ A j i) (hb : x ∈ B (k,l)) : (j,i) = (k,l) := by
    have used := posts.subset j i ha
    have same : i = l := by
      by_contra ne
      rcases hb with h | h
      · exact Set.disjoint_left.mp (Q.dis ne) used (posts.subset k l h)
      exact Set.disjoint_left.mp ((links k).avoid l i (Ne.symm ne)) h used
    subst l
    have other : x ∈ A k i := hb.elim id fun hc ↦
      posts.visits k i ⟨(links k).onRing i hc,used⟩
    have eq : j = k := by_contra fun ne ↦ Set.disjoint_left.mp (posts.apart i ne) ha other
    rw [eq]
  refine ⟨B,⟨?_,?_,?_,?_⟩,fun i ↦ .inl (posts.start i)⟩
  · rintro ⟨j,i⟩
    exact (posts.live j i).mono Set.subset_union_left
  · rintro ⟨j,i⟩ ⟨k,l⟩ x (ha|hc) (hb|hd)
    · exact unique ha (.inl hb)
    · exact unique ha (.inr hd)
    · exact (unique hb (.inr hc)).symm
    have eq : j = k := by_contra fun ne ↦ Set.disjoint_left.mp (dis ne)
      ((links j).onRing i hc) ((links k).onRing l hd)
    subst k
    have same : i = l := by_contra fun ne ↦ Set.disjoint_left.mp ((links j).dis ne) hc hd
    rw [same]
  · rintro ⟨j,i⟩
    obtain ⟨x,used,hc⟩ := (links j).first i
    exact Tied.merge (posts.tied j i) ((links j).tied i)
      ⟨x,posts.visits j i ⟨(links j).onRing i hc,used⟩,hc⟩
  · rintro (⟨j,i⟩|⟨j,i⟩)
    · obtain ⟨x,hx,y,hy,edge⟩ := (links j).last i
      exact ⟨x,.inr hx,y,.inl (posts.visits j _ hy),edge⟩
    obtain ⟨x,hx,y,hy,edge⟩ := posts.step j i
    exact ⟨x,.inl hx,y,.inl hy,edge⟩

end GroupOptimization.DeltaModularIP.Shared.Journey

/-! # Ordered crossings of a selected family of rings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem paid :
    open DirectedPaths WallGraph Traversal in
    ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V}
      {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
      Nest a b p Y R → Heights Q (same R) u v → ∀ i j, ∀ x,
      ∀ l r : Fin ((Q.line x).n+1), l ≤ r → (Q.line x).pos l ∈ R i →
      (Q.line x).pos r ∈ R j → i ≠ j → u ((Q.line x).pos l) < u ((Q.line x).pos r) := paidOf rising

theorem back :
    open DirectedPaths WallGraph Traversal in
    ∀ {E V I : Type} {k : ℕ} {a b : E → V} {p : I → V}
      {Y : Set V} {R : Fin k → Set V} {Q : Family a b p Y} {u v : V → ℤ},
      Nest a b p Y R → Heights Q (same R) u v → ∀ i j, ∀ x,
      ∀ l r : Fin ((Q.line x).n+1), l ≤ r → (Q.line x).pos l ∈ R j →
      (Q.line x).pos r ∈ R i →
      ∀ z, i < z → z < j → straddles (R z) u v (u ((Q.line x).pos l)) := returnOf paid rising

theorem ordered :
    open DirectedPaths WallGraph Traversal in
    ∀ {E V : Type} [Fintype V] {k d t : ℕ} (a b : E → V) (p : Fin d → V)
      (Y : Set V) (R : Fin k → Set V), Nest a b p Y R → Paths a b p Y →
      (d+2)*t ≤ k →
      ∃ (Q : Family a b p Y) (s : Fin t ↪o Fin k), Proper Q (R ∘ s) := orderedOf choose count back

end GroupOptimization.DeltaModularIP.Shared.Journey

end
