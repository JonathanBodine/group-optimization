import GroupOptimization.DeltaModularIP.Shared.Timed.Band

/-! # Silent responses for rectangular tables -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def collect [Fintype I] (p : I → R) (w : Bits I) : Bits R :=
  fun r ↦ ∑ i, if p i = r then w i else 0

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Schedules of increments and column readings -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

abbrev Offset (R T : Type) := Bits R → Bits T → Bits R

abbrev Rule (R T : Type) := Bits R → Bits T → Bits R → Bits R → Prop

structure Schedule (R C I J : Type) where
  row : I → R
  col : J → C
  time : I → ℤ
  test : J → ℤ

def atTest (M : Schedule R C I J) (w : Bits I) (j : J) : Bits I :=
  fun i ↦ if M.test j ≤ M.time i then w i else 0

def value [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (x : Bits R) (z : Bits T) (a : Bits R) (c : C) :=
  evaluate P.base x c + (z ⬝ᵥ P.feed c) + evaluate P.jump (a + o x z) c

def runs [Fintype I] [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (M : Schedule R C I J) (x : Bits R) (z : Bits T) (a b : Bits R) (w : Bits I) :=
  b = a + collect M.row w ∧
    ∀ j, value P o x z (a + collect M.row (atTest M w j)) (M.col j) = 0

/-- A schedule realizes the specified relation, with no ambiguity in its internal
increments given the totals, external parameters, and both boundary states.
A true flag requires that at least one increment was used. -/
def realizes [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (F : Rule R T) (flag : Bool) :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (M : Schedule R C I J),
    (flag = true → Nonempty I) ∧
    (∀ x z a b, F x z a b ↔ ∃ w, runs P o M x z a b w) ∧
    ∀ x z a b u v, runs P o M x z a b u → runs P o M x z a b v → u = v

def finish (o : Offset R T) (F : Rule R T) (x : Bits R) (z : Bits T) :=
  F x z (o x z) (o x z + x)

def solution [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (F : Rule R T) :=
  (∀ z, ∃ x, finish o F x z ∧ evaluate P.out x = 0) ∧
    ∀ x y, finish o F x 0 → finish o F y 0 → x = y

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Sequential composition of schedules -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def precedes (M : Schedule R C I J) (N : Schedule R C E V) (l : ℤ) :=
  (∀ i j, N.test j ≤ M.time i + l) ∧ ∀ i j, N.time i < M.test j + l

def append (M : Schedule R C I J) (N : Schedule R C E V) (l : ℤ) :
    Schedule R C (I ⊕ E) (J ⊕ V) :=
  ⟨Sum.elim M.row N.row,Sum.elim M.col N.col,
    Sum.elim (fun i ↦ M.time i + l) N.time,Sum.elim (fun j ↦ M.test j + l) N.test⟩

def composite (F G : Rule R T) : Rule R T :=
  fun x z a b ↦ ∃ c, F x z a c ∧ G x z c b

def uniqueMid (F G : Rule R T) :=
  ∀ x z a b c d, F x z a c → G x z c b → F x z a d → G x z d b → c = d

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Separating schedules in time and splitting the run at their boundary -/

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Function

theorem offsetTimes :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {R C I J E V : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype V]
      (M : Schedule R C I J) (N : Schedule R C E V), ∃ l, precedes M N l := by
  intro R C I J E V _ _ _ _ M N
  let first (p : I × V) := (N.test p.2 - M.time p.1).natAbs
  let second (p : E × J) := (N.time p.1 - M.test p.2).natAbs
  refine ⟨↑(univ.sup first + univ.sup second + 1 : ℕ), ?_, ?_⟩
  · intro i j
    have h : (N.test j - M.time i).natAbs ≤ univ.sup first :=
      le_sup (f := first) (mem_univ (i,j))
    omega
  · intro i j
    have h : (N.time i - M.test j).natAbs ≤ univ.sup second :=
      le_sup (f := second) (mem_univ (i,j))
    omega

theorem appendRuns_of_split (split' : (
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {I J R : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → R) (w : Bits (I ⊕ J)),
      collect (Sum.elim p q) w = collect p (w ∘ Sum.inl) + collect q (w ∘ Sum.inr))) :
    open Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {R C S T I J E V : Type} [Fintype I] [Fintype E] [Fintype R] [Fintype T]
      (P : Data R C S T) (o : Offset R T) (M : Schedule R C I J) (N : Schedule R C E V)
      (l : ℤ), precedes M N l → ∀ x z a b w,
      runs P o (append M N l) x z a b w ↔ ∃ c,
        runs P o M x z a c (w ∘ Sum.inl) ∧ runs P o N x z c b (w ∘ Sum.inr) := by
  intro R C S T I J E V _ _ _ _ P o M N l before x z a b w
  have left (j : J) :
      collect (append M N l).row (atTest (append M N l) w (.inl j)) =
        collect M.row (atTest M (w ∘ Sum.inl) j) := by
    rw [show (append M N l).row = Sum.elim M.row N.row from rfl, split']
    have start : atTest (append M N l) w (.inl j) ∘ Sum.inl = atTest M (w ∘ Sum.inl) j := by
      funext i
      simp [append, atTest]
    have stop : atTest (append M N l) w (.inl j) ∘ Sum.inr = 0 := by
      funext i
      simp [append, atTest, (before.2 i j).not_ge]
    rw [start, stop, show collect N.row 0 = 0 by funext r; simp [collect], add_zero]
  have right (j : V) :
      collect (append M N l).row (atTest (append M N l) w (.inr j)) =
        collect M.row (w ∘ Sum.inl) + collect N.row (atTest N (w ∘ Sum.inr) j) := by
    rw [show (append M N l).row = Sum.elim M.row N.row from rfl, split']
    have all : atTest (append M N l) w (.inr j) ∘ Sum.inl = w ∘ Sum.inl := by
      funext i
      simp [append, atTest, before.1 i j]
    rw [all]
    rfl
  have total : collect (append M N l).row w =
      collect M.row (w ∘ Sum.inl) + collect N.row (w ∘ Sum.inr) := split' _ _ w
  constructor
  · rintro ⟨endState, tests⟩
    rw [total, ← add_assoc] at endState
    refine ⟨_, ⟨rfl, fun j ↦ ?_⟩, ⟨endState, fun j ↦ ?_⟩⟩
    · have h := tests (.inl j)
      rw [left] at h
      exact h
    · have h := tests (.inr j)
      rw [right, ← add_assoc] at h
      exact h
  · rintro ⟨_, ⟨rfl, testsM⟩, ⟨endState, testsN⟩⟩
    refine ⟨by rw [total, ← add_assoc]; exact endState, ?_⟩
    rintro (j | j)
    · rw [left]
      exact testsM j
    · rw [right, ← add_assoc]
      exact testsN j

end GroupOptimization.DeltaModularIP.Shared.Signal

/-! # Elementary increments and tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def free (D : Set R) : Rule R T := fun _ _ a b ↦ ∀ i ∉ D, b i = a i

def check [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (D : Set C) : Rule R T :=
  fun x z a b ↦ b = a ∧ ∀ c ∈ D, value P o x z a c = 0

end GroupOptimization.DeltaModularIP.Shared.Signal

end

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Relations
open scoped Classical

theorem freeRows :
    open Matrix Module Binary Function Cap Saturation in
    open Border Timed in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (D : Set R) (r : Bool), (r = true → D.Nonempty) → realizes P o (free D) r := by
  intro R C S T _ _ P o D r flag
  let M : Schedule R C D Empty := ⟨Subtype.val, Empty.elim, fun _ ↦ 0, Empty.elim⟩
  have inside (w : Bits D) (i : D) : collect M.row w i.val = w i := by
    unfold collect
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun j _ ne ↦ ite_eq_right (fun eq ↦ ne (Subtype.ext eq))
  have outside (w : Bits D) (i : R) (hi : i ∉ D) : collect M.row w i = 0 := by
    refine sum_eq_zero fun j _ ↦ ite_eq_right ?_
    intro eq
    exact hi (eq ▸ j.property)
  refine ⟨D, Empty, inferInstance, inferInstance, M, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := flag h
    exact ⟨⟨i, hi⟩⟩
  · intro x z a b
    constructor
    · intro fixed
      let w : Bits D := fun i ↦ b i - a i
      refine ⟨w, ?_, fun j ↦ Empty.elim j⟩
      funext i
      rw [Pi.add_apply]
      by_cases hi : i ∈ D
      · rw [inside w ⟨i, hi⟩]
        exact (add_sub_cancel _ _).symm
      · rw [outside w i hi, add_zero]
        exact fixed i hi
    · rintro ⟨w, rfl, _⟩ i hi
      rw [Pi.add_apply, outside w i hi, add_zero]
  · intro x z a b u v left right
    have eq := add_left_cancel (left.1.symm.trans right.1)
    funext i
    rw [← inside u i, eq, inside]

theorem checkCols :
    open Matrix Module Binary Function Cap Saturation in
    open Border Timed in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (D : Set C), D.Finite → realizes P o (check P o D) false := by
  intro R C S T _ _ P o D finite
  let _ := finite.fintype
  let M : Schedule R C Empty D := ⟨Empty.elim, Subtype.val, Empty.elim, fun _ ↦ 0⟩
  have zero (w : Bits Empty) : collect M.row w = 0 := by
    funext i
    simp [collect]
  refine ⟨Empty, D, inferInstance, inferInstance, M, by simp, ?_, ?_⟩
  · intro x z a b
    simp only [check, runs, zero, add_zero]
    constructor
    · exact fun h ↦ ⟨0, h.1, fun c ↦ h.2 c c.property⟩
    · exact fun ⟨_, eq, test⟩ ↦ ⟨eq, fun c hc ↦ test ⟨c, hc⟩⟩
  · intro _ _ _ _ _ _ _ _
    exact Subsingleton.elim _ _

end GroupOptimization.DeltaModularIP.Shared.Signal

/-! # Copying values along links in either direction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def linked [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (i j : R) :=
  ∃ c, ∀ x z a, value P o x z a c = 0 ↔ a i = a j

def overwrite (i j : R) : R → R := fun r ↦ if r = i then j else r

def executable [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (f : R → R) :=
  realizes P o (fun _ _ a b ↦ b = a ∘ f) false ∧
  realizes P o (fun _ _ a b ↦ a = b ∘ f) false

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Moving an ordered list of stored values to the left -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def along [Fintype T] (P : Data (Fin n) C S T) (o : Offset (Fin n) T) :=
  ∀ i j : Fin n, i.val+1 = j.val → linked P o i j

def through (p q : I → R) : Rule R T := fun _ _ a b ↦ ∀ i, a (p i) = b (q i)

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Adding checks at both boundaries of a route -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def guarded [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (D E : Set C) (F : Rule R T) : Rule R T :=
  fun x z a b ↦ (∀ c ∈ D, value P o x z a c = 0) ∧ (∀ c ∈ E, value P o x z b c = 0) ∧
    F x z a b

def joinEnds (D E : Set (Fin n)) (p q : Fin k → Fin (n+1)) : Rule (Fin (n+1)) T :=
  fun _ _ a b ↦ (∀ i ∈ D, a i.castSucc = a i.succ) ∧ (∀ i ∈ E, b i.castSucc = b i.succ) ∧
    ∀ u, a (p u) = b (q u)

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Endpoint values for incidence paths -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

abbrev Road (n : ℕ) (S T : Type) := Data (Fin (n+1)) (Fin n) S T

abbrev Label (n : ℕ) := Fin (n+1) × Bool

def integrate (v : Bits (Fin n)) : Bits (Fin (n+1)) :=
  fun i ↦ ∑ j : Fin n, if j.val < i.val then v j else 0

def offset [Fintype T] (P : Road n S T) : Offset (Fin (n+1)) T :=
  fun x z ↦ integrate (fun j ↦ evaluate P.base x j + (z ⬝ᵥ P.feed j))

def ends [Fintype T] (P : Road n S T) (x : Bits (Fin (n+1))) (z : Bits T) : Bits (Label n) :=
  fun i ↦ offset P x z i.1 + if i.2 then x i.1 else 0

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Cancellation of integrated offsets along an incidence path -/

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Border Timed

theorem integrateStep :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n : ℕ} (v : Bits (Fin n)), integrate v 0 = 0 ∧
      ∀ i : Fin n, integrate v i.castSucc + integrate v i.succ = v i := by
  intro n v
  constructor
  · simp [integrate]
  intro i
  unfold integrate
  rw [← sum_add_distrib, sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ ne
  have same : j.val < i.succ.val ↔ j.val < i.castSucc.val := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  simp only [same, CharTwo.add_self_eq_zero]

theorem incidence :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n : ℕ} {S T : Type} (P : Road n S T), path P → ∀ a i,
      evaluate P.jump a i = a i.castSucc + a i.succ := by
  intro n S T P pathP a i
  have ne : i.castSucc ≠ i.succ := (show i.castSucc < i.succ from Nat.lt_succ_self _).ne
  have pair : univ.filter (fun r ↦ r = i.castSucc ∨ r = i.succ) = {i.castSucc,i.succ} := by
    ext r
    simp
  unfold path at pathP
  simp only [evaluate, pathP, mul_ite, mul_one, mul_zero, ← sum_filter, pair]
  rw [sum_pair ne]

theorem values :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations in
    ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T), path P →
      (∀ x z a i, value P (offset P) x z a i = a i.castSucc + a i.succ) ∧ along P (offset P) := by
  intro n S T _ P pathP
  have read (x z a i) : value P (offset P) x z a i = a i.castSucc + a i.succ := by
    rw [value, incidence P pathP, Pi.add_apply, Pi.add_apply, add_add_add_comm
      (a i.castSucc), offset, (integrateStep _).2 i]
    rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨read,?_⟩
  intro i j adj
  let e : Fin n := ⟨i.val,by omega⟩
  have left : e.castSucc = i := Fin.ext rfl
  have right : e.succ = j := Fin.ext adj
  refine ⟨e,?_⟩
  intro x z a
  rw [read, left, right]
  exact (by decide : ∀ u v : ZMod 2, u + v = 0 ↔ u = v) _ _

end GroupOptimization.DeltaModularIP.Shared.Signal

/-! # A forbidden routing of endpoint equalities -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

structure Routing (n k : ℕ) where
  left : Set (Fin n)
  right : Set (Fin n)
  src : Fin k → Fin (n+1)
  dst : Fin k → Fin (n+1)
  first : StrictMono src
  last : StrictMono dst

def meets (D : Routing n k) (v : Bits (Label n)) :=
  (∀ i ∈ D.left, v (i.castSucc,false) = v (i.succ,false)) ∧
  (∀ i ∈ D.right, v (i.castSucc,true) = v (i.succ,true)) ∧
    ∀ u, v (D.src u,false) = v (D.dst u,true)

def solves [Fintype T] (P : Road n S T) (D : Routing n k) :=
  (∀ z, ∃ x, meets D (ends P x z) ∧ evaluate P.out x = 0) ∧
    ∀ x, meets D (ends P x 0) → x = 0

end GroupOptimization.DeltaModularIP.Shared.Signal

end

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Border Timed
open scoped Classical

theorem collectEval :
    open Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {I R C : Type} [Fintype I] [Fintype R] (p : I → R) (w : Bits I) (f : R → Bits C),
      evaluate f (collect p w) = evaluate (f ∘ p) w := by
  intro I R C _ _ p w f
  funext c
  simp only [evaluate, collect, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single_of_mem (p i) (mem_univ _)]
  · simp
  · intro r _ ne
    simp [ne.symm]

theorem splitSum :
    open Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {I J R : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → R) (w : Bits (I ⊕ J)),
      collect (Sum.elim p q) w = collect p (w ∘ Sum.inl) + collect q (w ∘ Sum.inr) := by
  intro I J R _ _ p q w
  funext r
  unfold collect
  rw [Fintype.sum_sum_type]
  rfl

theorem readTest :
    open Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {R C S T I J : Type} [Fintype I] [Fintype R] [Fintype T]
      (P : Data R C S T) (M : Schedule R C I J) (w : Bits I) (j : J),
      evaluate (table P M.row M.col M.time M.test).entry w j =
        evaluate P.base (collect M.row w) (M.col j) +
        evaluate P.jump (collect M.row (atTest M w j)) (M.col j) := by
  intro R C S T I J _ _ _ P M w j
  rw [collectEval, collectEval]
  unfold evaluate
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : M.test j ≤ M.time i <;> simp [table, reading, atTest, h, mul_add]

theorem closed :
    open Matrix Module Binary Function Cap Saturation in
    open Relations in
    ∀ {R C S T I J : Type} [Fintype I] [Fintype R] [Fintype T]
      (P : Data R C S T) (o : Offset R T) (M : Schedule R C I J)
      (x : Bits R) (z : Bits T) (w : Bits I),
      runs P o M x z (o x z) (o x z + x) w ↔
        x = collect M.row w ∧ ∀ j,
          evaluate (table P M.row M.col M.time M.test).entry w j = z ⬝ᵥ P.feed (M.col j) := by
  intro R C S T I J _ _ _ P o M x z w
  have cancel (a b : Relations.Bits R) : a + b + a = b := by
    funext i
    exact (show ∀ u v : ZMod 2, u + v + u = v by decide) (a i) (b i)
  have test : ∀ a b c : ZMod 2, a + b + c = 0 ↔ a + c = b := by decide
  simp only [runs, value, add_right_inj, cancel, test]
  apply and_congr_right
  intro eq
  apply forall_congr'
  intro j
  rw [eq, readTest P M w j]

end GroupOptimization.DeltaModularIP.Shared.Signal

/-! # Composing schedules with a unique intermediate state -/

namespace GroupOptimization.DeltaModularIP.Shared.Signal

theorem compose_of_append (shift : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {R C I J E V : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype V]
      (M : Schedule R C I J) (N : Schedule R C E V), ∃ l, precedes M N l)) (run : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {R C S T I J E V : Type} [Fintype I] [Fintype E] [Fintype R] [Fintype T]
      (P : Data R C S T) (o : Offset R T) (M : Schedule R C I J) (N : Schedule R C E V)
      (l : ℤ), precedes M N l → ∀ x z a b w,
      runs P o (append M N l) x z a b w ↔ ∃ c,
        runs P o M x z a c (w ∘ Sum.inl) ∧ runs P o N x z c b (w ∘ Sum.inr))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (F G : Rule R T) (r s : Bool), realizes P o F r → realizes P o G s →
      uniqueMid F G → realizes P o (composite F G) (r || s) := by
  rintro R C S T _ _ P o F G r s ⟨I,J,_,_,M,liveM,repM,uniqM⟩
    ⟨E,V,_,_,N,liveN,repN,uniqN⟩ mid
  obtain ⟨l,order⟩ := shift M N
  have split := run P o M N l order
  refine ⟨I ⊕ E,J ⊕ V,inferInstance,inferInstance,append M N l,?_,?_,?_⟩
  · intro live
    rcases Bool.or_eq_true_iff.mp live with left | right
    · exact (liveM left).map Sum.inl
    exact (liveN right).map Sum.inr
  · intro x z a b
    constructor
    · rintro ⟨c,first,last⟩
      obtain ⟨u,hu⟩ := (repM x z a c).mp first
      obtain ⟨v,hv⟩ := (repN x z c b).mp last
      exact ⟨Sum.elim u v,(split _ _ _ _ _).mpr ⟨c,hu,hv⟩⟩
    rintro ⟨w,hw⟩
    obtain ⟨c,hu,hv⟩ := (split _ _ _ _ _).mp hw
    exact ⟨c,(repM x z a c).mpr ⟨_,hu⟩,(repN x z c b).mpr ⟨_,hv⟩⟩
  intro x z a b u v hu hv
  obtain ⟨c,uc,cu⟩ := (split _ _ _ _ _).mp hu
  obtain ⟨d,vd,dv⟩ := (split _ _ _ _ _).mp hv
  have eq := mid x z a b c d ((repM _ _ _ _).mpr ⟨_,uc⟩) ((repN _ _ _ _).mpr ⟨_,cu⟩)
    ((repM _ _ _ _).mpr ⟨_,vd⟩) ((repN _ _ _ _).mpr ⟨_,dv⟩)
  subst d
  funext i
  cases i with
  | inl i => exact congrFun (uniqM _ _ _ _ _ _ uc vd) i
  | inr i => exact congrFun (uniqN _ _ _ _ _ _ cu dv) i

theorem rewriteRule :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (F G : Rule R T) (r s : Bool), realizes P o F r → (s = true → r = true) →
      (∀ x z a b, F x z a b ↔ G x z a b) → realizes P o G s := by
  rintro R C S T _ _ P o F G r s ⟨I,J,_,_,M,live,rep,uniq⟩ flag same
  exact ⟨I,J,inferInstance,inferInstance,M,live ∘ flag,
    fun x z a b ↦ (same x z a b).symm.trans (rep x z a b),uniq⟩

end GroupOptimization.DeltaModularIP.Shared.Signal

/-! # Composing schedules when the intermediate state is unique -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem appendRuns :
    open Relations Border Timed in
    ∀ {R C S T I J E V : Type} [Fintype I] [Fintype E] [Fintype R] [Fintype T]
      (P : Data R C S T) (o : Offset R T) (M : Schedule R C I J) (N : Schedule R C E V)
      (l : ℤ), precedes M N l → ∀ x z a b w,
      runs P o (append M N l) x z a b w ↔ ∃ c,
        runs P o M x z a c (w ∘ Sum.inl) ∧ runs P o N x z c b (w ∘ Sum.inr) := appendRuns_of_split splitSum

theorem compose :
    open Relations Border Timed in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (F G : Rule R T) (r s : Bool), realizes P o F r → realizes P o G s →
      uniqueMid F G → realizes P o (composite F G) (r || s) := compose_of_append offsetTimes appendRuns

end GroupOptimization.DeltaModularIP.Shared.Signal

end

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Relations

private theorem overwrite_spec {R : Type} (i j : R) (ne : i ≠ j) (a b : Bits R) :
    ((∀ r, r ≠ i → b r = a r) ∧ b i = b j) ↔ b = a ∘ overwrite i j := by
  constructor
  · rintro ⟨fixed, eq⟩
    funext r
    by_cases same : r = i
    · subst r
      simpa [overwrite] using eq.trans (fixed j ne.symm)
    · simpa [overwrite, same] using fixed r same
  · rintro rfl
    exact ⟨fun r diff ↦ by simp [overwrite, diff], by simp [overwrite, ne.symm]⟩

theorem copy :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Border Timed in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (i j : R), i ≠ j → linked P o i j → executable P o (overwrite i j) := by
  rintro R C S T _ _ P o i j ne ⟨c, read⟩
  have changeRow := freeRows P o {i} false (by simp)
  have checkCol := checkCols P o {c} (Set.finite_singleton c)
  constructor
  · have forward := compose P o _ _ _ _ changeRow checkCol
      (fun _ _ _ _ _ _ _ h _ k ↦ h.1.symm.trans k.1)
    refine rewriteRule P o _ _ _ _ forward (by simp) ?_
    intro x z a b
    simp [composite, free, check, read, overwrite_spec i j ne]
  · have backward := compose P o _ _ _ _ checkCol changeRow
      (fun _ _ _ _ _ _ h _ k _ ↦ h.1.trans k.1.symm)
    refine rewriteRule P o _ _ _ _ backward (by simp) ?_
    intro x z a b
    rw [← overwrite_spec i j ne b a]
    simp [composite, free, check, read]
    simp [and_comm, eq_comm]

theorem identity :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Border Timed in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T), executable P o id := by
  intro R C S T _ _ P o
  have same := freeRows P o ∅ false (by simp)
  constructor
  · refine rewriteRule P o _ _ _ _ same id ?_
    intro x z a b
    simp [free, funext_iff]
  · refine rewriteRule P o _ _ _ _ same id ?_
    intro x z a b
    simp [free, funext_iff, eq_comm]

theorem combine :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Border Timed in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (f g : R → R), executable P o f → executable P o g → executable P o (f ∘ g) := by
  intro R C S T _ _ P o f g hf hg
  constructor
  · have forward := compose P o _ _ _ _ hf.1 hg.1
      (fun _ _ _ _ _ _ h _ k _ ↦ h.trans k.symm)
    refine rewriteRule P o _ _ _ _ forward (by simp) ?_
    intro x z a b
    simp [composite, Function.comp_assoc]
  · have backward := compose P o _ _ _ _ hg.2 hf.2
      (fun _ _ _ _ _ _ _ h _ k ↦ h.trans k.symm)
    refine rewriteRule P o _ _ _ _ backward (by simp) ?_
    intro x z a b
    simp [composite, Function.comp_assoc]

end GroupOptimization.DeltaModularIP.Shared.Signal

/-! # Executable slides and ordered packing -/

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Function Timed

theorem slide_of_copy (cpy : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (i j : R), i ≠ j → linked P o i j → executable P o (overwrite i j))) (ident : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T), executable P o id)) (comp' : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (f g : R → R), executable P o f → executable P o g → executable P o (f ∘ g))) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {C S T : Type} [Fintype T] {n : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T),
      along P o → ∀ i j, i ≤ j → ∃ f, executable P o f ∧ f i = j ∧
        ∀ u, u < i ∨ j < u → f u = u := by
  intro C S T _ n P o path i j le
  obtain ⟨d,dist⟩ := Nat.exists_eq_add_of_le (show i.val ≤ j.val from le)
  induction d generalizing i with
  | zero =>
    have eq : i = j := Fin.ext dist.symm
    exact ⟨id,ident P o,eq,fun _ _ ↦ rfl⟩
  | succ d ih =>
    let a : Fin n := ⟨i.val+1,by omega⟩
    have ia : i < a := Nat.lt_succ_self _
    have aj : j.val = a.val + d := by change j.val = i.val+1+d; omega
    obtain ⟨f,exec,moved,off⟩ := ih a (by omega) aj
    have put := cpy P o i a ia.ne (path i a rfl)
    refine ⟨f ∘ overwrite i a,comp' P o _ _ exec put,?_,?_⟩
    · simp [overwrite,moved]
    intro u outside
    have ne : u ≠ i := by omega
    rw [comp_apply,overwrite,ite_eq_right ne]
    exact off u (outside.imp_left (fun lt ↦ lt.trans ia))

private theorem lower {n k : ℕ} {e : Fin k → Fin n} (mono : StrictMono e)
    (i : Fin k) : i.val ≤ (e i).val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have step : (e i.castSucc).val < (e i.succ).val :=
        mono (show i.castSucc < i.succ from Nat.lt_succ_self _)
      exact Nat.succ_le_of_lt (ih.trans_lt step)

theorem pack_of_slide (slide' : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {C S T : Type} [Fintype T] {n : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T),
      along P o → ∀ i j, i ≤ j → ∃ f, executable P o f ∧ f i = j ∧
        ∀ u, u < i ∨ j < u → f u = u)) (ident : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T), executable P o id)) (comp' : (
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (f g : R → R), executable P o f → executable P o g → executable P o (f ∘ g))) :
    open Finset Matrix Module Binary Cap Saturation in
    open scoped Classical in
    open Relations Border in
    ∀ {C S T : Type} [Fintype T] {n k : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T)
      (h : k ≤ n) (e : Fin k → Fin n), along P o → StrictMono e →
      ∃ f, executable P o f ∧ ∀ i, f (Fin.castLE h i) = e i := by
  intro C S T _ n k P o h e path mono
  have pack (t : ℕ) (bound : t ≤ k) : ∃ f, executable P o f ∧
      (∀ i : Fin k, i.val < t → f (Fin.castLE h i) = e i) ∧
      (∀ i : Fin k, t ≤ i.val → f (e i) = e i) := by
    induction t with
    | zero => exact ⟨id,ident P o,fun i lt ↦ (Nat.not_lt_zero _ lt).elim,fun _ _ ↦ rfl⟩
    | succ t ih =>
      obtain ⟨f,exec,done,fresh⟩ := ih (by omega)
      let i : Fin k := ⟨t,bound⟩
      obtain ⟨g,run,hit,off⟩ := slide' P o path (Fin.castLE h i) (e i) (lower mono i)
      refine ⟨f ∘ g,comp' P o _ _ exec run,?_,?_⟩
      · intro j lt
        rw [comp_apply]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with prev | cur
        · rw [off _ (.inl (show Fin.castLE h j < Fin.castLE h i from prev))]
          exact done j prev
        have eq : j = i := Fin.ext cur
        rw [eq,hit]
        exact fresh i le_rfl
      intro j next
      rw [comp_apply,off _ (.inr (mono (show i < j from next)))]
      exact fresh j (by omega)
  obtain ⟨f,exec,done,_⟩ := pack k le_rfl
  exact ⟨f,exec,fun i ↦ done i i.isLt⟩

end GroupOptimization.DeltaModularIP.Shared.Signal

/-! # Routing through a common set of stored positions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

theorem bridge :
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      {I : Type} (p q r : I → R) (f g : R → R), executable P o f → executable P o g →
      (∀ i, f (r i) = p i) → (∀ i, g (r i) = q i) → ((Set.range r)ᶜ).Nonempty →
      realizes P o (through p q) true := by
  intro R C S T _ _ P o I p q r f g ef eg first last unused
  let F : Rule R T := fun _ _ a b ↦ b = a ∘ f
  let G : Rule R T := fun _ _ a b ↦ a = b ∘ g
  let U : Set R := (Set.range r)ᶜ
  have middle := freeRows P o U true (fun _ ↦ unused)
  have start : uniqueMid F (free U) :=
    fun _ _ _ _ _ _ hc _ hd _ ↦ Eq.trans hc (Eq.symm hd)
  have stop : uniqueMid (composite F (free U)) G :=
    fun _ _ _ _ _ _ _ hc _ hd ↦ Eq.trans hc (Eq.symm hd)
  have both := compose P o _ G _ false (compose P o F (free U) false true ef.1 middle start)
    eg.2 stop
  refine rewriteRule P o _ _ _ _ both (fun e ↦ e) ?_
  intro x z a b
  constructor
  · rintro ⟨d,⟨c,hc,hd⟩,out⟩ i
    change c = a ∘ f at hc
    change d = b ∘ g at out
    have eq := hd (r i) (fun h ↦ h (Set.mem_range_self i))
    rw [out,hc,Function.comp_apply,Function.comp_apply,first,last] at eq
    exact eq.symm
  intro agrees
  refine ⟨b ∘ g,⟨a ∘ f,rfl,?_⟩,rfl⟩
  intro v hv
  obtain ⟨i,rfl⟩ := (show v ∈ Set.range r from not_not.mp hv)
  rw [Function.comp_apply,Function.comp_apply,first,last]
  exact (agrees i).symm

theorem route_of_pack (push : (
    ∀ {C S T : Type} [Fintype T] {n k : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T)
      (h : k ≤ n) (e : Fin k → Fin n), along P o → StrictMono e →
      ∃ f, executable P o f ∧ ∀ i, f (Fin.castLE h i) = e i)) :
    ∀ {C S T : Type} [Fintype T] {n k : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T)
      (p q : Fin k → Fin n), along P o → k < n → StrictMono p → StrictMono q →
      realizes P o (through p q) true := by
  intro C S T _ n k P o p q line size hp hq
  obtain ⟨f,ef,first⟩ := push P o size.le p line hp
  obtain ⟨g,eg,last⟩ := push P o size.le q line hq
  apply bridge P o p q (Fin.castLE size.le) f g ef eg first last
  refine ⟨⟨k,size⟩,?_⟩
  rintro ⟨i,eq⟩
  have same : i.val = k := congrArg Fin.val eq
  exact i.isLt.ne same

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Routing retained values in their existing order -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem slide :
    open Relations Border Timed in
    ∀ {C S T : Type} [Fintype T] {n : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T),
      along P o → ∀ i j, i ≤ j → ∃ f, executable P o f ∧ f i = j ∧
        ∀ u, u < i ∨ j < u → f u = u := slide_of_copy copy identity combine

theorem pack :
    open Relations Border Timed in
    ∀ {C S T : Type} [Fintype T] {n k : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T)
      (h : k ≤ n) (e : Fin k → Fin n), along P o → StrictMono e →
      ∃ f, executable P o f ∧ ∀ i, f (Fin.castLE h i) = e i := pack_of_slide slide identity combine

theorem route :
    open Relations Border Timed in
    ∀ {C S T : Type} [Fintype T] {n k : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T)
      (p q : Fin k → Fin n), along P o → k < n → StrictMono p → StrictMono q →
      realizes P o (through p q) true := route_of_pack pack

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Testing the two boundary states of a route -/

namespace GroupOptimization.DeltaModularIP.Shared.Signal

theorem guard :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (D E : Set C) (F : Rule R T) (r : Bool), D.Finite → E.Finite → realizes P o F r →
      realizes P o (guarded P o D E F) r := by
  intro R C S T _ _ P o D E F r finD finE act
  have start := compose P o _ _ _ _ (checkCols P o D finD) act
    (fun _ _ _ _ _ _ h _ g _ ↦ h.1.trans g.1.symm)
  have both := compose P o _ _ _ _ start (checkCols P o E finE)
    (fun _ _ _ _ _ _ _ h _ g ↦ h.1.symm.trans g.1)
  refine rewriteRule P o _ _ _ _ both (by simp) ?_
  intro x z a b
  constructor
  · rintro ⟨c, ⟨d, ⟨rfl, left⟩, run⟩, rfl, right⟩
    exact ⟨left, right, run⟩
  · rintro ⟨left, right, run⟩
    exact ⟨b, ⟨a, ⟨rfl, left⟩, run⟩, rfl, right⟩

theorem guardRoute :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed in
    ∀ {C S T : Type} [Fintype T] {n k : ℕ} (P : Data (Fin (n+1)) C S T)
      (o : Offset (Fin (n+1)) T) (D E : Set (Fin n)) (p q : Fin k → Fin (n+1)),
      along P o → k < n+1 → StrictMono p → StrictMono q →
      realizes P o (joinEnds D E p q) true := by
  intro C S T _ n k P o D E p q links small hp hq
  choose col test using fun i : Fin n ↦ links i.castSucc i.succ rfl
  have run := route P o p q links small hp hq
  have both := guard P o (col '' D) (col '' E) _ _
    (D.toFinite.image col) (E.toFinite.image col) run
  refine rewriteRule P o _ _ _ _ both id ?_
  intro x z a b
  simp only [guarded, Set.forall_mem_image, test, through, joinEnds]

end GroupOptimization.DeltaModularIP.Shared.Signal

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Relations Border Timed

private theorem integrate_add {n : ℕ} (v w : Bits (Fin n)) :
    integrate (v + w) = integrate v + integrate w := by
  funext i
  simp only [integrate, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

private theorem offset_add {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T)
    (x y : Bits (Fin (n+1))) (z u : Bits T) :
    offset P (x+y) (z+u) = offset P x z + offset P y u := by
  unfold offset
  rw [← integrate_add]
  congr 1
  funext i
  simp only [evaluate, Pi.add_apply, add_mul, sum_add_distrib, add_dotProduct]
  ac_rfl

theorem endRules_of_incidence (total : (
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {n : ℕ} (v : Bits (Fin n)), integrate v 0 = 0 ∧
      ∀ i : Fin n, integrate v i.castSucc + integrate v i.succ = v i)) (image : (
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {n : ℕ} {S T : Type} (P : Road n S T), path P → ∀ a i,
      evaluate P.jump a i = a i.castSucc + a i.succ)) :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T),
      (∀ x y z u, ends P (x+y) (z+u) = ends P x z + ends P y u) ∧
      (∀ x z i, ends P x z (i,false) + ends P x z (i,true) = x i) ∧
      (∀ x z, ends P x z (0,false) = 0) ∧
      (∀ x z (i : Fin n) b, path P →
        ends P x z (i.castSucc,b) + ends P x z (i.succ,b) =
          evaluate (fun s j ↦ reading P s j b) x i + (z ⬝ᵥ P.feed i)) := by
  intro n S T _ P
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z u
    funext i
    simp only [ends, offset_add, Pi.add_apply]
    split
    · ac_rfl
    · simp
  · intro x z i
    have cancel : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    simp [ends, cancel]
  · intro x z
    simp [ends, offset, (total _).1]
  · intro x z i b pathP
    have step : offset P x z i.castSucc + offset P x z i.succ =
        evaluate P.base x i + (z ⬝ᵥ P.feed i) :=
      (total (fun j ↦ evaluate P.base x j + (z ⬝ᵥ P.feed j))).2 i
    cases b
    · simpa [ends, reading] using step
    · have sum : evaluate (fun s j ↦ reading P s j true) x i =
          evaluate P.base x i + evaluate P.jump x i := by
        simp [evaluate, reading, mul_add, sum_add_distrib]
      simp only [ends, ite_true, sum, image P pathP x i]
      rw [add_add_add_comm, step]
      ac_rfl

end GroupOptimization.DeltaModularIP.Shared.Signal

/-! # Both sides of the path in terminal coordinates -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem endRules :
    open Relations Border Timed in
    ∀ {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T),
      (∀ x y z u, ends P (x+y) (z+u) = ends P x z + ends P y u) ∧
      (∀ x z i, ends P x z (i,false) + ends P x z (i,true) = x i) ∧
      (∀ x z, ends P x z (0,false) = 0) ∧
      (∀ x z (i : Fin n) b, path P →
        ends P x z (i.castSucc,b) + ends P x z (i.succ,b) =
          evaluate (fun s j ↦ reading P s j b) x i + (z ⬝ᵥ P.feed i)) := endRules_of_incidence integrateStep incidence

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # A square restriction retaining all row information -/

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Relations Border Function Matrix Module Submodule
open scoped Classical

private theorem detects_iff {I J : Type} [Fintype I] (f : I → Bits J) :
    detects f ↔ LinearIndependent (ZMod 2) f := by
  have eq (x : Bits I) : evaluate f x = ∑ i, x i • f i := by
    funext j
    rw [Finset.sum_apply]
    rfl
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h x zero i
    exact congrFun (h x ((eq x).trans zero)) i
  intro h x zero
  exact funext (h x ((eq x).symm.trans zero))

theorem extractSquare :
    open Finset Binary Cap Saturation in
    open Timed in
    ∀ {I J : Type} [Fintype I] [Fintype J] (f : I → Bits J), detects f →
      ∃ q : I → J, Injective q ∧ detects (fun i j ↦ f i (q j)) := by
  intro I J _ _ f det
  let M := Matrix.of f
  have rows : LinearIndependent (ZMod 2) M.row := (detects_iff f).mp det
  obtain ⟨B,_,_,spans,cols⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) M.col) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at spans
  have same : span (ZMod 2) (Set.range (M.col ∘ (Subtype.val : B → J))) =
      span (ZMod 2) (Set.range M.col) := by
    rw [Set.range_comp,Subtype.range_coe]
    exact le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr spans)
  have ind : LinearIndependent (ZMod 2) (M.col ∘ (Subtype.val : B → J)) := cols
  have card : Fintype.card I = Fintype.card B := by
    rw [← finrank_span_eq_card rows,← finrank_span_eq_card ind,same,
      ← M.rank_eq_finrank_span_cols,M.rank_eq_finrank_span_row]
  let e := Fintype.equivOfCardEq card
  let q := (Subtype.val : B → J) ∘ e
  let N := M.submatrix id q
  have full : LinearIndependent (ZMod 2) N.col := ind.comp e e.injective
  refine ⟨q,Subtype.val_injective.comp e.injective,(detects_iff N.row).mpr ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
    ← N.rank_eq_finrank_span_row,N.rank_eq_finrank_span_cols,finrank_span_eq_card full]

theorem noSilent :
    open Finset Binary Cap Saturation in
    open Timed in
    ∀ {I J S T : Type} [Fintype I] [Fintype J] [Nonempty I] (A : Chart I J S T),
      valid A → detects A.entry → ¬silent A := by
  intro I J S T _ _ _ A validA det quiet
  obtain ⟨q,inj,detect⟩ := extractSquare A.entry det
  apply validA id q injective_id inj
  refine ⟨inferInstance,rfl,detect,?_⟩
  intro t
  obtain ⟨x,feed,zero⟩ := quiet t
  exact ⟨x,funext fun i ↦ congrFun feed (q i),zero⟩

end GroupOptimization.DeltaModularIP.Shared.Signal

/-! # Uniqueness at zero rules out silent realizations -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

theorem forbidden :
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T)
      (o : Offset R T) (F : Rule R T), admissible P → realizes P o F true → ¬solution P o F := by
  rintro R C S T _ _ P o F good ⟨I,J,iI,iJ,M,used,spec,uniq⟩ ⟨sol,only⟩
  have : Nonempty I := used rfl
  let B := table P M.row M.col M.time M.test
  have detectsB : detects B.entry := by
    intro w van
    have ok (v : Bits I) (ker : evaluate B.entry v = 0) :
        runs P o M (collect M.row v) 0 (o (collect M.row v) 0) (o (collect M.row v) 0 + collect M.row v) v := by
      rw [closed]
      refine ⟨rfl,fun j ↦ ?_⟩
      change evaluate B.entry v j = _
      rw [ker,Pi.zero_apply,zero_dotProduct]
    have h₁ := ok w van
    have h₂ := ok 0 (by ext j; simp [evaluate])
    have eq := only (collect M.row w) (collect M.row 0) ((spec _ _ _ _).mpr ⟨w,h₁⟩) ((spec _ _ _ _).mpr ⟨0,h₂⟩)
    rw [eq] at h₁
    exact uniq _ _ _ _ _ _ h₁ h₂
  apply noSilent B (good M.row M.col M.time M.test) detectsB
  intro t
  let z : Bits T := Pi.single t 1
  obtain ⟨x,works,quiet⟩ := sol z
  obtain ⟨w,hw⟩ := (spec _ _ _ _).mp works
  obtain ⟨rfl,tests⟩ := (closed _ _ _ _ _ _).mp hw
  refine ⟨w,funext fun j ↦ ?_,?_⟩
  · change evaluate B.entry w j = P.feed (M.col j) t
    exact (tests j).trans (by simp [z])
  · rw [collectEval] at quiet
    exact quiet

end GroupOptimization.DeltaModularIP.Shared.Signal

end

/-! # Endpoint conditions in a routed occurrence table -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

theorem endCondition :
    ∀ {n k : ℕ} {S T : Type} [Fintype T] (P : Road n S T) (D : Routing n k) x z,
      finish (offset P) (joinEnds D.left D.right D.src D.dst) x z ↔ meets D (ends P x z) := by
  intro n k S T _ P D x z
  simp only [finish,joinEnds,meets,ends,Pi.add_apply,Bool.false_eq_true,↓reduceIte,add_zero]

theorem noRouting :
    ∀ {n k : ℕ} {S T : Type} [Fintype T] (P : Road n S T) (D : Routing n k),
      path P → admissible P → k < n+1 → ¬solves P D := by
  intro n k S T _ P D hp good size solvesD
  obtain ⟨_,line⟩ := values P hp
  have run := guardRoute P (offset P) D.left D.right D.src D.dst line size D.first D.last
  apply forbidden P _ _ good run
  constructor
  · intro z
    obtain ⟨x,hx,out⟩ := solvesD.1 z
    exact ⟨x,(endCondition P D x z).mpr hx,out⟩
  intro x y hx hy
  exact (solvesD.2 x ((endCondition P D x 0).mp hx)).trans
    (solvesD.2 y ((endCondition P D y 0).mp hy)).symm

end GroupOptimization.DeltaModularIP.Shared.Signal

end
