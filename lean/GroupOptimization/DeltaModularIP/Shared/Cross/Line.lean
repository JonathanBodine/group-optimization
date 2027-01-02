import GroupOptimization.DeltaModularIP.Shared.Sample.Moves
import GroupOptimization.DeltaModularIP.Shared.Timed.Band

/-! # Internal readings and cross readings of a homogeneous ordered sample -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

structure Pattern (R C S T : Type) where
  inner : Data R C S T
  upper : R → Bits C
  lower : R → Bits C

def outer (P : Pattern R C S T) : Data R C S T :=
  ⟨P.upper,P.upper + P.lower,P.inner.out,P.inner.feed⟩

def sample (P : Pattern R C S T) (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ) :
    Band I J S T :=
  ⟨table P.inner p q x y,fun i j ↦ P.upper (p i) (q j),fun i j ↦ P.lower (p i) (q j)⟩

def consistent (P : Pattern R C S T) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ),
    enough (sample P p q x y)

def ordered (P : Pattern R C S T) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → C) (x : I → ℤ) (y : J → ℤ),
    ∃ (u : I → ℤ) (v : J → ℤ),
    ∀ i j, let a := (table P.inner p q x y).entry i j
           (a ≠ P.upper (p i) (q j) → v j < u i) ∧
           (a ≠ P.lower (p i) (q j) → u i < v j)

end GroupOptimization.DeltaModularIP.Shared.Cross

end

/-! # Forced comparisons and directed walks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

abbrev Vertex (R C : Type) := R ⊕ C

def arc (P : Pattern R C S T) : Vertex R C → Vertex R C → ℤ → ℤ → Prop
  | .inl i, .inr j, a, b => reading P.inner i j (decide (b ≤ a)) ≠ P.lower i j
  | .inr j, .inl i, b, a => reading P.inner i j (decide (b ≤ a)) ≠ P.upper i j
  | _, _, _, _ => False

def step (P : Pattern R C S T) (i j : Vertex R C) := ∀ a, ∃ b, arc P i j a b

def fixedArc (P : Pattern R C S T) (i j : Vertex R C) := ∀ a b, arc P i j a b

abbrev walk (P : Pattern R C S T) := Relation.ReflTransGen (step P)

def before (P : Pattern R C S T) (i j : Vertex R C) :=
  ∃ a b, walk P i a ∧ fixedArc P a b ∧ walk P b j

def timedArc (P : Pattern R C S T) (i j : Vertex R C × ℤ) := arc P i.1 j.1 i.2 j.2

end GroupOptimization.DeltaModularIP.Shared.Cross

end

/-! # Two possible orientations of the sampled incidences -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def spatial (P : Pattern R C S T) (i : R) (j : C) := P.inner.jump i j = 1

def hits (P : Pattern R C S T) (i : R) (j : C) := P.upper i j ≠ P.lower i j

def firstBit (P : Pattern R C S T) (i : R) (j : C) := decide (P.inner.base i j = P.lower i j)

end GroupOptimization.DeltaModularIP.Shared.Cross

end

/-! # Spatial edges choose both readings and fixed edges choose one -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

theorem read :
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P → ∀ i j,
      (∀ b, reading P.inner i j b = P.upper i j ∨ reading P.inner i j b = P.lower i j) ∧
      (spatial P i j → hits P i j ∧ ∀ b,
        reading P.inner i j b = if b = firstBit P i j then P.upper i j else P.lower i j) := by
  intro R C S T P hp i j
  have all (b : Bool) : reading P.inner i j b = P.upper i j ∨
      reading P.inner i j b = P.lower i j := by
    obtain ⟨u,v,test⟩ := hp (fun _ : Unit ↦ i) (fun _ : Unit ↦ j)
      (fun _ ↦ 0) (fun _ ↦ if b then 0 else 1)
    have h := test () ()
    have sign : decide ((if b then (0 : ℤ) else 1) ≤ 0) = b := by cases b <;> decide
    simp only [table,sign] at h
    by_contra! bad
    exact (h.1 bad.1).not_ge (h.2 bad.2).le
  refine ⟨all,?_⟩
  intro edge
  have both := all true
  have one := all false
  have bit : ∀ a c d : ZMod 2, a + 1 = c ∨ a + 1 = d → a = c ∨ a = d →
      c ≠ d ∧ ∀ b : Bool, (if b then a + 1 else a) = if b = decide (a = d) then c else d := by
    decide
  unfold spatial at edge
  simpa only [hits,reading,edge,firstBit] using! bit (P.inner.base i j) (P.upper i j)
    (P.lower i j) (by simpa only [reading,edge,ite_true] using both) one

end GroupOptimization.DeltaModularIP.Shared.Cross

end

/-! # An induced path in the cross readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def line (A : Data R C S T) (u : ℤ → R) (v : ℤ → C) :=
  ∀ a b, A.jump (u a) (v b) = 1 ↔ a = b ∨ a = b+1

def tied (P : Pattern R C S T) (i j : Vertex R C) := walk P i j ∧ walk P j i

end GroupOptimization.DeltaModularIP.Shared.Cross

end

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Timed

private theorem columnTime (a : ℤ) (bit : Bool) : ∃ b, decide (b ≤ a) = bit := by
  cases bit
  · exact ⟨a+1, decide_eq_false (by omega)⟩
  · exact ⟨a, decide_eq_true le_rfl⟩

private theorem rowTime (b : ℤ) (bit : Bool) : ∃ a, decide (b ≤ a) = bit := by
  cases bit
  · exact ⟨b-1, decide_eq_false (by omega)⟩
  · exact ⟨b, decide_eq_true le_rfl⟩

theorem linksOf (rd : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P → ∀ i j,
      (∀ b, reading P.inner i j b = P.upper i j ∨ reading P.inner i j b = P.lower i j) ∧
      (spatial P i j → hits P i j ∧ ∀ b,
        reading P.inner i j b = if b = firstBit P i j then P.upper i j else P.lower i j))) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P → ∀ i j,
      (spatial P i j → walk P (.inl i) (.inr j) ∧ walk P (.inr j) (.inl i)) ∧
      (¬spatial P i j → hits P i j →
        (P.inner.base i j = P.upper i j ∧ before P (.inl i) (.inr j)) ∨
        (P.inner.base i j = P.lower i j ∧ before P (.inr j) (.inl i))) := by
  intro R C S T P ord i j
  obtain ⟨choices, switch⟩ := rd P ord i j
  constructor
  · intro spatial
    obtain ⟨ne, rule⟩ := switch spatial
    constructor
    · apply Relation.ReflTransGen.single
      intro a
      obtain ⟨b, time⟩ := columnTime a (firstBit P i j)
      refine ⟨b, ?_⟩
      rw [arc, time, rule, ite_eq_left rfl]
      exact ne
    · apply Relation.ReflTransGen.single
      intro b
      obtain ⟨a, time⟩ := rowTime b (!firstBit P i j)
      refine ⟨a, ?_⟩
      rw [arc, time, rule, ite_eq_right (by simp)]
      exact Ne.symm ne
  · intro flat ne
    have zero : P.inner.jump i j = 0 :=
      ((show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _).resolve_right flat
    have fixed (b : Bool) : reading P.inner i j b = P.inner.base i j := by
      simp [reading, zero]
    rcases choices false with up | down
    · rw [fixed] at up
      refine .inl ⟨up, _, _, .refl, ?_, .refl⟩
      intro a b
      rw [arc, fixed, up]
      exact ne
    · rw [fixed] at down
      refine .inr ⟨down, _, _, .refl, ?_, .refl⟩
      intro b a
      rw [arc, fixed, down]
      exact Ne.symm ne

end GroupOptimization.DeltaModularIP.Shared.Cross

/-! # Consistent orientation at every shared endpoint -/

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Timed

private theorem bitOrder (rd : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P → ∀ i j,
      (∀ b, reading P.inner i j b = P.upper i j ∨ reading P.inner i j b = P.lower i j) ∧
      (spatial P i j → hits P i j ∧ ∀ b,
        reading P.inner i j b = if b = firstBit P i j then P.upper i j else P.lower i j))) {R C S T : Type} {P : Pattern R C S T}
    (ord : ordered P) {i : R} {j : C} (live : spatial P i j) (b : Bool) (u v : ℤ)
    (cmp : (reading P.inner i j b ≠ P.upper i j → v < u) ∧
      (reading P.inner i j b ≠ P.lower i j → u < v)) :
    u < v ↔ b = firstBit P i j := by
  obtain ⟨ne, read⟩ := (rd P ord i j).2 live
  rw [read] at cmp
  split at cmp
  · next eq => exact iff_of_true (cmp.2 ne) eq
  · next diff => exact iff_of_false (cmp.1 (Ne.symm ne)).not_gt diff

theorem orientationOf (rd : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P → ∀ i j,
      (∀ b, reading P.inner i j b = P.upper i j ∨ reading P.inner i j b = P.lower i j) ∧
      (spatial P i j → hits P i j ∧ ∀ b,
        reading P.inner i j b = if b = firstBit P i j then P.upper i j else P.lower i j))) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      (∀ i j k, spatial P i j → spatial P i k → firstBit P i j = firstBit P i k) ∧
      (∀ i k j, spatial P i j → spatial P k j → firstBit P i j = firstBit P k j) := by
  intro R C S T P ord
  constructor
  · intro i j k ij ik
    obtain ⟨u,v,cmp⟩ := ord (fun _ : Bool ↦ i) (fun b : Bool ↦ if b then k else j)
      (fun b ↦ if b then 2 else 0) (fun _ ↦ 1)
    have a := bitOrder rd ord ij false (u false) (v false) (cmp false false)
    have b := bitOrder rd ord ij true (u true) (v false) (cmp true false)
    have c := bitOrder rd ord ik false (u false) (v true) (cmp false true)
    have d := bitOrder rd ord ik true (u true) (v true) (cmp true true)
    cases hj : firstBit P i j <;> cases hk : firstBit P i k <;>
      simp [hj,hk] at a b c d ⊢ <;> omega
  · intro i k j ij kj
    obtain ⟨u,v,cmp⟩ := ord (fun b : Bool ↦ if b then k else i) (fun _ : Bool ↦ j)
      (fun _ ↦ 1) (fun b ↦ if b then 2 else 0)
    have a := bitOrder rd ord ij true (u false) (v false) (cmp false false)
    have b := bitOrder rd ord ij false (u false) (v true) (cmp false true)
    have c := bitOrder rd ord kj true (u true) (v false) (cmp true false)
    have d := bitOrder rd ord kj false (u true) (v true) (cmp true true)
    cases hi : firstBit P i j <;> cases hk : firstBit P k j <;>
      simp [hi,hk] at a b c d ⊢ <;> omega

end GroupOptimization.DeltaModularIP.Shared.Cross

namespace GroupOptimization.DeltaModularIP.Shared.Cross

private theorem stamp {R C S T : Type} {P : Pattern R C S T} {i j : Vertex R C}
    (h : walk P i j) :
    ∃ t : ℤ, Relation.ReflTransGen (timedArc P) (i, 0) (j, t) := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | tail _ next ih =>
    obtain ⟨s, prev⟩ := ih
    obtain ⟨t, edge⟩ := next s
    exact ⟨t, .tail prev edge⟩

private theorem closeWalk {V : Type} {E : V → V → Prop} {x y z : V}
    (path : Relation.ReflTransGen E x y) (last : E y z) : Relation.TransGen E x z := by
  induction path generalizing z with
  | refl => exact .single last
  | tail _ edge ih => exact .tail (ih edge) last

theorem noReturnOf (nc : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      ∀ v, ¬Relation.TransGen (timedArc P) v v)) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      ∀ i j, fixedArc P i j → ¬walk P j i := by
  intro R C S T P ord i j fixed back
  obtain ⟨t, path⟩ := stamp back
  exact nc P ord (j, 0) (closeWalk path (fixed t 0))

theorem beforeOf (nr : (
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      ∀ i j, fixedArc P i j → ¬walk P j i)) :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      (∀ i, ¬before P i i) ∧ (∀ i j, before P i j → walk P i j) ∧
      (∀ i j k, walk P i j → before P j k → before P i k) ∧
      (∀ i j k, before P i j → walk P j k → before P i k) ∧
      (∀ i j k, before P i j → before P j k → before P i k) := by
  intro R C S T P ord
  have travel (i j) (h : before P i j) : walk P i j := by
    obtain ⟨a, b, left, edge, right⟩ := h
    exact (left.tail (show step P a b from fun t ↦ ⟨0, edge t 0⟩)).trans right
  have prepend (i j k) (h : walk P i j) (cmp : before P j k) : before P i k := by
    obtain ⟨a, b, left, edge, right⟩ := cmp
    exact ⟨a, b, h.trans left, edge, right⟩
  refine ⟨?_, travel, prepend, ?_, fun i j k h ↦ prepend i j k (travel i j h)⟩
  · rintro i ⟨a, b, left, edge, right⟩
    exact nr P ord a b edge (right.trans left)
  · rintro i j k ⟨a, b, left, edge, right⟩ h
    exact ⟨a, b, left, edge, right.trans h⟩

end GroupOptimization.DeltaModularIP.Shared.Cross

/-! # Ordered samples exclude directed cycles of timed arcs -/

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Relation
open scoped Classical

private theorem finite_walk {V : Type} {r : V → V → Prop} {x y : V}
    (h : TransGen r x y) :
    ∃ A : Finset V, ∀ f : V → ℤ,
      (∀ i ∈ A, ∀ j ∈ A, r i j → f i < f j) → f x < f y := by
  induction h with
  | @single y e =>
    exact ⟨{x, y}, fun _ hf ↦ hf x (by simp) y (by simp) e⟩
  | @tail y z _ e ih =>
    obtain ⟨A, hA⟩ := ih
    refine ⟨insert y (insert z A), fun f hf ↦ lt_trans (hA f ?_) (hf y
      (by simp) z (by simp) e)⟩
    exact fun i hi j hj ↦ hf i (by simp [hi]) j (by simp [hj])

theorem noTimedCycle :
    open Function Filter in
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      ∀ v, ¬Relation.TransGen (timedArc P) v v := by
  intro R C S T P ord v h
  obtain ⟨A, hA⟩ := finite_walk h
  let I := {z : R × ℤ // (Sum.inl z.1, z.2) ∈ A}
  let J := {z : C × ℤ // (Sum.inr z.1, z.2) ∈ A}
  let : Fintype I := Fintype.ofInjective
    (fun z : I ↦ (⟨(Sum.inl z.val.1, z.val.2), z.property⟩ : ↥A))
    (fun _ _ eq ↦ Subtype.ext (Prod.ext
      (Sum.inl.inj (congrArg Prod.fst (congrArg Subtype.val eq)))
      (congrArg (fun z : ↥A ↦ z.val.2) eq)))
  let : Fintype J := Fintype.ofInjective
    (fun z : J ↦ (⟨(Sum.inr z.val.1, z.val.2), z.property⟩ : ↥A))
    (fun _ _ eq ↦ Subtype.ext (Prod.ext
      (Sum.inr.inj (congrArg Prod.fst (congrArg Subtype.val eq)))
      (congrArg (fun z : ↥A ↦ z.val.2) eq)))
  obtain ⟨u, w, order⟩ := ord (fun i : I ↦ i.val.1) (fun j : J ↦ j.val.1)
    (fun i ↦ i.val.2) (fun j ↦ j.val.2)
  let f : Vertex R C × ℤ → ℤ
    | (.inl i, a) => if hi : (Sum.inl i, a) ∈ A then u ⟨(i,a), hi⟩ else 0
    | (.inr j, b) => if hj : (Sum.inr j, b) ∈ A then w ⟨(j,b), hj⟩ else 0
  refine (lt_irrefl (f v)) (hA f ?_)
  rintro ⟨i, a⟩ hi ⟨j, b⟩ hj e
  cases i with
  | inl i =>
    cases j with
    | inl j => exact False.elim e
    | inr j =>
      simp only [f, dite_eq_left hi, dite_eq_left hj]
      exact (order ⟨(i,a), hi⟩ ⟨(j,b), hj⟩).2 e
  | inr i =>
    cases j with
    | inr j => exact False.elim e
    | inl j =>
      simp only [f, dite_eq_left hi, dite_eq_left hj]
      exact (order ⟨(j,b), hj⟩ ⟨(i,a), hi⟩).1 e

end GroupOptimization.DeltaModularIP.Shared.Cross

/-! # Simultaneously realizing the observations on every finite selection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

structure Observes (G : Series X) (D : X → Data V W S T)
    (p : R → X → V) (q : C → X → W) (P : Pattern R C S T) : Prop where
  good : ∀ᶠ x in G.one, admissible (D x)
  same : ∀ᶠ z : X × X in G.pair, D z.1 = D z.2
  out : ∀ i, ∀ᶠ x in G.one, (D x).out (p i x) = P.inner.out i
  feed : ∀ j, ∀ᶠ x in G.one, (D x).feed (q j x) = P.inner.feed j
  diag : ∀ i j b, ∀ᶠ x in G.one, reading (D x) (p i x) (q j x) b = reading P.inner i j b
  above : ∀ i j b, ∀ᶠ z : X × X in G.pair,
    reading (D z.1) (p i z.1) (q j z.2) b = P.upper i j
  below : ∀ i j b, ∀ᶠ z : X × X in G.pair,
    reading (D z.2) (p i z.2) (q j z.1) b = P.lower i j

end GroupOptimization.DeltaModularIP.Shared.Cross

end

/-! # Shared orientations along spatial links -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Function Filter
open scoped Classical

theorem orientation :
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      (∀ i j k, spatial P i j → spatial P i k → firstBit P i j = firstBit P i k) ∧
      (∀ i k j, spatial P i j → spatial P k j → firstBit P i j = firstBit P k j) := orientationOf read

theorem links :
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P → ∀ i j,
      (spatial P i j → walk P (.inl i) (.inr j) ∧ walk P (.inr j) (.inl i)) ∧
      (¬spatial P i j → hits P i j →
        (P.inner.base i j = P.upper i j ∧ before P (.inl i) (.inr j)) ∨
        (P.inner.base i j = P.lower i j ∧ before P (.inr j) (.inl i))) := linksOf read

end GroupOptimization.DeltaModularIP.Shared.Cross

end

/-! # Comparing spatial components -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Function Filter
open scoped Classical

theorem noReturn :
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      ∀ i j, fixedArc P i j → ¬walk P j i := noReturnOf noTimedCycle

theorem beforeLaws :
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      (∀ i, ¬before P i i) ∧ (∀ i j, before P i j → walk P i j) ∧
      (∀ i j k, walk P i j → before P j k → before P i k) ∧
      (∀ i j k, before P i j → walk P j k → before P i k) ∧
      (∀ i j k, before P i j → before P j k → before P i k) := beforeOf noReturn

end GroupOptimization.DeltaModularIP.Shared.Cross

end

/-! # Realizing a finite timed pattern on arbitrarily many copies -/

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Filter Border Timed Sample

theorem consistentOf (ls : (
    open GroupOptimization.DeltaModularIP.Shared.Sample in
    open Finset Function in
    open scoped Classical in
    open Relations in
    ∀ {X : Type} (G : Series X) {p : X → Prop} {q : X × X → Prop},
      (∀ᶠ x in G.one, p x) → (∀ᶠ z in G.pair, q z) → ∀ t : ℕ,
      ∃ f : Fin t → X, (∀ i, p (f i)) ∧ ∀ i j, i < j → q (f i,f j))) :
    open Finset Function in
    open scoped Classical in
    open Relations in
    ∀ {X V W R C S T : Type}
      {G : Series X} {D : X → Data V W S T} {p : R → X → V} {q : C → X → W}
      {P : Pattern R C S T}, Observes G D p q P → consistent P := by
  intro X V W R C S T G D p q P obs I J _ _ a b x y k
  let bit (i : I) (j : J) := decide (y j ≤ x i)
  have single : ∀ᶠ z in G.one, admissible (D z) ∧
      (∀ i, (D z).out (p (a i) z) = P.inner.out (a i)) ∧
      (∀ j, (D z).feed (q (b j) z) = P.inner.feed (b j)) ∧
      ∀ i j, reading (D z) (p (a i) z) (q (b j) z) (bit i j) =
        reading P.inner (a i) (b j) (bit i j) := by
    exact obs.good.and ((eventually_all.mpr fun i ↦ obs.out (a i)).and
      ((eventually_all.mpr fun j ↦ obs.feed (b j)).and
        (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ obs.diag (a i) (b j) (bit i j))))
  have pairs : ∀ᶠ z : X × X in G.pair, D z.1 = D z.2 ∧ ∀ i j,
      reading (D z.1) (p (a i) z.1) (q (b j) z.2) (bit i j) = P.upper (a i) (b j) ∧
      reading (D z.2) (p (a i) z.2) (q (b j) z.1) (bit i j) = P.lower (a i) (b j) := by
    exact obs.same.and (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      (obs.above (a i) (b j) (bit i j)).and (obs.below (a i) (b j) (bit i j)))
  obtain ⟨f,one,two⟩ := ls G single pairs (k+1)
  have same (u) : D (f 0) = D (f u) := by
    rcases (Fin.zero_le u).eq_or_lt with eq | lt
    · rw [eq]
    exact (two _ _ lt).1
  let rows (u : Fin (k+1) × I) := p (a u.2) (f u.1)
  let cols (v : Fin (k+1) × J) := q (b v.2) (f v.1)
  have eq : table (D (f 0)) rows cols (x ∘ Prod.snd) (y ∘ Prod.snd) =
      tile (sample P a b x y) (k+1) := by
    apply Chart.mk.injEq _ _ _ _ _ _ |>.mpr
    refine ⟨?_,?_,?_⟩
    · funext ⟨u,i⟩ ⟨v,j⟩
      rw [same u]
      change reading (D (f u)) (p (a i) (f u)) (q (b j) (f v)) (bit i j) =
        if u < v then P.upper (a i) (b j) else if v < u then P.lower (a i) (b j)
        else reading P.inner (a i) (b j) (bit i j)
      split
      · next lt => exact ((two _ _ lt).2 i j).1
      · next notLt =>
          split
          · next gt => exact ((two _ _ gt).2 i j).2
          · next notGt =>
              rw [le_antisymm (le_of_not_gt notGt) (le_of_not_gt notLt)]
              exact (one v).2.2.2 i j
    · funext ⟨u,i⟩
      rw [same u]
      exact (one u).2.1 i
    · funext ⟨v,j⟩
      rw [same v]
      exact (one v).2.2.1 j
  refine ⟨k+1,Nat.le_succ _,?_⟩
  rw [← eq]
  exact (one 0).1 _ _ _ _

end GroupOptimization.DeltaModularIP.Shared.Cross

/-! # Finite restrictions of the sampled pattern repeat arbitrarily often -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Finset Function Filter
open scoped Classical

theorem observationConsistency :
    open Relations Border Timed Sample in
    ∀ {X V W R C S T : Type}
      {G : Series X} {D : X → Data V W S T} {p : R → X → V} {q : C → X → W}
      {P : Pattern R C S T}, Observes G D p q P → consistent P := consistentOf Sample.lists

end GroupOptimization.DeltaModularIP.Shared.Cross

end

/-! # Propagation along a line of spatial links -/

namespace GroupOptimization.DeltaModularIP.Shared.Cross

private theorem propagate {r : ℤ → ℤ → Prop}
    (refl : ∀ i, r i i) (symm : ∀ i j, r i j → r j i)
    (trans : ∀ i j k, r i j → r j k → r i k)
    (next : ∀ i, r i (i + 1)) (a b : ℤ) : r a b := by
  have forward (x y : ℤ) (h : x ≤ y) : r x y := by
    have run (n : ℕ) : r x (x + n) := by
      induction n with
      | zero => simpa using refl x
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact trans _ _ _ ih (next _)
    have eq : y = x + (y-x).toNat := by omega
    exact eq.symm ▸ run (y-x).toNat
  rcases le_total a b with h | h
  · exact forward a b h
  · exact symm _ _ (forward b a h)

theorem lineWalk :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      ∀ u v, line P.inner u v →
      ∀ a b, tied P (.inl (u a)) (.inl (u b)) ∧ tied P (.inl (u a)) (.inr (v b)) := by
  intro R C S T P ord u v line a b
  have diag (i : ℤ) := (links P ord (u i) (v i)).1 ((line i i).2 (.inl rfl))
  have adj (i : ℤ) := (links P ord (u (i+1)) (v i)).1 ((line (i+1) i).2 (.inr rfl))
  have rows : tied P (.inl (u a)) (.inl (u b)) := by
    apply propagate (r := fun i j ↦ tied P (.inl (u i)) (.inl (u j))) _ _ _ _ a b
    · exact fun _ ↦ ⟨.refl, .refl⟩
    · exact fun _ _ h ↦ ⟨h.2, h.1⟩
    · exact fun _ _ _ h k ↦ ⟨h.1.trans k.1, k.2.trans h.2⟩
    · exact fun i ↦ ⟨(diag i).1.trans (adj i).2, (adj i).1.trans (diag i).2⟩
  exact ⟨rows, rows.1.trans (diag b).1, (diag b).2.trans rows.2⟩

theorem induced :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      ∀ u v, line P.inner u v → line (outer P) u v := by
  intro R C S T P ord u v line a b
  have bit : ∀ x y : ZMod 2, x + y = 1 ↔ x ≠ y := by decide
  change P.upper (u a) (v b) + P.lower (u a) (v b) = 1 ↔ _
  rw [bit, ← line]
  constructor
  · intro hit
    by_contra none
    have path := (lineWalk P ord u v line a b).2
    obtain ⟨irrefl, _, _, follow, _⟩ := beforeLaws P ord
    rcases (links P ord (u a) (v b)).2 none hit with h | h
    · exact irrefl _ (follow _ _ _ h.2 path.2)
    · exact irrefl _ (follow _ _ _ h.2 path.1)
  · exact fun h ↦ ((read P ord _ _).2 h).1

theorem firstAlong :
    open Finset Function Filter in
    open scoped Classical in
    open Relations Border Timed Sample in
    ∀ {R C S T : Type} (P : Pattern R C S T), ordered P →
      ∀ u v, line P.inner u v →
      ∃ b : Bool, ∀ a c, (a = c ∨ a = c+1) → firstBit P (u a) (v c) = b := by
  intro R C S T P ord u v line
  obtain ⟨row, col⟩ := orientation P ord
  have diag (i : ℤ) := (line i i).2 (.inl rfl)
  have adj (i : ℤ) := (line (i+1) i).2 (.inr rfl)
  let f := fun i ↦ firstBit P (u i) (v i)
  have step (i : ℤ) : f i = f (i+1) :=
    (col _ _ _ (diag i) (adj i)).trans (row _ _ _ (adj i) (diag (i+1)))
  refine ⟨f 0, ?_⟩
  intro a c h
  apply (row _ _ _ ((line a c).2 h) (diag a)).trans
  exact propagate (r := fun i j ↦ f i = f j) (fun _ ↦ rfl)
    (fun _ _ h ↦ h.symm) (fun _ _ _ h k ↦ h.trans k) step a 0

end GroupOptimization.DeltaModularIP.Shared.Cross

/-! # Extracting a pattern from the two sampling filters -/

namespace GroupOptimization.DeltaModularIP.Shared.Cross

open Timed Sample Filter

theorem extract :
    open Finset Function in
    open scoped Classical in
    open Relations Border in
    ∀ {X V W R C S T : Type} [Fintype S] [Fintype T]
      (G : Series X) (D : X → Data V W S T) (p : R → X → V) (q : C → X → W),
      (∀ᶠ x in G.one, admissible (D x)) → (∀ᶠ z : X × X in G.pair, D z.1 = D z.2) →
      (∀ i j, ∀ᶠ z : X × X in G.pair,
        (D z.1).jump (p i z.1) (q j z.2) = 0 ∧ (D z.2).jump (p i z.2) (q j z.1) = 0) →
      ∃ P, Observes G D p q P := by
  intro X V W R C S T _ _ G D p q good same off
  choose out ho using fun i ↦ stable G.one (fun x ↦ (D x).out (p i x))
  choose feed hf using fun j ↦ stable G.one (fun x ↦ (D x).feed (q j x))
  choose base hb using fun i j ↦ stable G.one (fun x ↦ (D x).base (p i x) (q j x))
  choose jump hj using fun i j ↦ stable G.one (fun x ↦ (D x).jump (p i x) (q j x))
  choose upper hu using fun i j ↦ stable G.pair (fun z ↦ (D z.1).base (p i z.1) (q j z.2))
  choose lower hl using fun i j ↦ stable G.pair (fun z ↦ (D z.2).base (p i z.2) (q j z.1))
  refine ⟨⟨⟨base,jump,out,feed⟩,upper,lower⟩,good,same,ho,hf,?_,?_,?_⟩
  · intro i j b
    filter_upwards [hb i j,hj i j] with x h k
    simp only [reading,h,k]
  · intro i j b
    filter_upwards [hu i j,off i j] with z h k
    simp [reading,h,k.1]
  intro i j b
  filter_upwards [hl i j,off i j] with z h k
  simp [reading,h,k.2]

end GroupOptimization.DeltaModularIP.Shared.Cross
