import GroupOptimization.DeltaModularIP.Shared.Strip.Observe

/-! # A binary chart with two labelled borders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

structure Chart (R C S T : Type) where
  entry : R → Bits C
  out : R → Bits S
  feed : C → Bits T

def evaluate [Fintype R] (f : R → Bits C) (x : Bits R) : Bits C :=
  fun j ↦ ∑ i, x i * f i j

def detects [Fintype R] (f : R → Bits C) :=
  ∀ x, evaluate f x = 0 → x = 0

def silent [Fintype R] (A : Chart R C S T) :=
  ∀ t, ∃ x, evaluate A.entry x = (fun j ↦ A.feed j t) ∧ evaluate A.out x = 0

def obstruction [Fintype R] [Fintype C] (A : Chart R C S T) :=
  Nonempty R ∧ Fintype.card R = Fintype.card C ∧ detects A.entry ∧ silent A

def pick (A : Chart R C S T) (p : I → R) (q : J → C) : Chart I J S T :=
  ⟨fun i j ↦ A.entry (p i) (q j), A.out ∘ p, A.feed ∘ q⟩

def valid (A : Chart R C S T) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : I → R) (q : J → C),
    Injective p → Injective q → ¬obstruction (pick A p q)

def normalized [Fintype R] (A : Chart R C S T) :=
  display (⊤ : Space R) (Exterior.rowMap A.entry)

def transposeChart (A : Chart R C S T) : Chart C R T S :=
  ⟨fun j i ↦ A.entry i j,A.feed,A.out⟩

def Bounded : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ w : ℕ, ∀ {R C S T : Type}
    [Fintype R] [Fintype C] [Fintype S] [Fintype T] (A : Chart R C S T),
    Fintype.card S ≤ h → Fintype.card T ≤ h → valid A → linearWidth (normalized A) ≤ w

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # Copies with a common diagonal, upper and lower block -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

structure Band (R C S T : Type) where
  middle : Chart R C S T
  upper : R → Bits C
  lower : R → Bits C

def rise (B : Band R C S T) := B.middle.entry + B.upper

def fall (B : Band R C S T) := B.middle.entry + B.lower

def tile (B : Band R C S T) (t : ℕ) : Chart (Fin t × R) (Fin t × C) S T :=
  ⟨fun i j ↦ if i.1 < j.1 then B.upper i.2 j.2 else
    if j.1 < i.1 then B.lower i.2 j.2 else B.middle.entry i.2 j.2,
   fun i ↦ B.middle.out i.2,fun j ↦ B.middle.feed j.2⟩

def slice (x : Bits (Fin n × R)) (i : Fin n) : Bits R := fun j ↦ x (i,j)

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # Adjacent and terminal readings of a band -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Relations Finset

variable {R C S T : Type} [Fintype R] {n : ℕ}

private theorem total_eval (f : R → Bits C) (x : Bits (Fin n × R)) (c : C) :
    evaluate f (∑ i, slice x i) c = ∑ i, ∑ r, x (i,r) * f r c := by
  simp only [evaluate, Finset.sum_apply, slice, sum_mul]
  rw [sum_comm]

private theorem adjacent (B : Band R C S T) (x : Bits (Fin (n+1) × R)) (c : C)
    (i : Fin n) (j : Fin (n+1)) :
    (∑ r, x (j,r) * (tile B (n+1)).entry (j,r) (i.castSucc,c)) +
    (∑ r, x (j,r) * (tile B (n+1)).entry (j,r) (i.succ,c)) =
      (if j = i.castSucc then evaluate (rise B) (slice x j) c else 0) +
      (if j = i.succ then evaluate (fall B) (slice x j) c else 0) := by
  have succ : i.succ.val = i.castSucc.val + 1 := rfl
  have step : i.castSucc < i.succ := by omega
  by_cases l : j = i.castSucc
  · subst j
    simp [tile, step, step.ne, evaluate, slice, rise, mul_add, sum_add_distrib]
  by_cases r : j = i.succ
  · subst j
    simp [tile, step, step.not_gt, step.ne', evaluate, slice, fall, mul_add,
      sum_add_distrib, add_comm]
  rcases show j < i.castSucc ∨ i.succ < j by omega with h | h
  · simp [tile, l, r, h, h.trans step, CharTwo.add_self_eq_zero]
  · simp [tile, l, r, h, step.trans h, h.not_gt, (step.trans h).not_gt, CharTwo.add_self_eq_zero]

theorem difference :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] (B : Band R C S T) {n : ℕ}
      (x : Bits (Fin (n+1) × R)) (i : Fin n),
      let y := evaluate (tile B (n+1)).entry x
      slice y i.castSucc + slice y i.succ =
        evaluate (rise B) (slice x i.castSucc) + evaluate (fall B) (slice x i.succ) := by
  intro R C S T _ B n x i y
  funext c
  simp only [Pi.add_apply, y, slice, evaluate, Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  simp_rw [adjacent B x c i]
  rw [sum_add_distrib]
  simp [evaluate, slice]

private theorem at_last (B : Band R C S T) (x : Bits (Fin (n+1) × R)) (c : C)
    (j : Fin (n+1)) :
    (∑ r, x (j,r) * (tile B (n+1)).entry (j,r) (Fin.last n,c)) =
      (if j = Fin.last n then evaluate (rise B) (slice x j) c else 0) +
      ∑ r, x (j,r) * B.upper r c := by
  by_cases hit : j = Fin.last n
  · subst j
    simp [tile, evaluate, rise, slice, mul_add, sum_add_distrib, add_assoc, CharTwo.add_self_eq_zero]
  have lt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last _) hit
  simp [tile, lt, hit]

theorem last :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] (B : Band R C S T) {n : ℕ}
      (x : Bits (Fin (n+1) × R)),
      slice (evaluate (tile B (n+1)).entry x) (Fin.last n) =
        evaluate (rise B) (slice x (Fin.last n)) + evaluate B.upper (∑ i, slice x i) := by
  intro R C S T _ B n x
  funext c
  rw [Pi.add_apply, total_eval]
  unfold slice
  rw [evaluate, Fintype.sum_prod_type]
  simp_rw [at_last B x c]
  rw [sum_add_distrib]
  simp
  rfl

theorem total :
    open Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] (B : Band R C S T) {n : ℕ}
      (x : Bits (Fin n × R)),
      evaluate (tile B n).out x = evaluate B.middle.out (∑ i, slice x i) := by
  intro R C S T _ B n x
  funext s
  rw [total_eval, evaluate, Fintype.sum_prod_type]
  rfl

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # A shortest circuit in the two step graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def successors (r : I → I → Prop) (D : Set I) :=
  D.Nonempty ∧ ∀ i ∈ D, ∃ j ∈ D, r i j

def bottom (r : I → I → Prop) (D : Set I) :=
  successors r D ∧ ∀ E ⊆ D, successors r E → E = D

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # Alternating arcs in repeated blocks -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def narrow (B : Band R C S T) (p : I → R) (q : J → C) : Band I J S T :=
  ⟨pick B.middle p q,fun i j ↦ B.upper (p i) (q j),fun i j ↦ B.lower (p i) (q j)⟩

def step (B : Band R C S T) (x y : R) :=
  ∃ j, rise B x j = 1 ∧ fall B y j = 1

def circuit (B : Band R R S T) (p : Equiv.Perm R) :=
  (∀ i j, rise B i j = if i = j then 1 else 0) ∧
  (∀ i j, fall B i j = if i = p j then 1 else 0)

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # A diagonal and its border products -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def independent (A : Chart R C S T) (p : I → R) (q : I → C) :=
  ∀ i j, A.entry (p i) (q j) = if i = j then 1 else 0

def outer (A : Chart R C S T) (i : R) (j : C) : Bits (T × S) :=
  fun z ↦ A.feed j z.1 * A.out i z.2

def supportAt (A : Chart R C S T) (d : Bits T) (i : R) :=
  {j | A.feed j = d ∧ A.entry i j = 1}

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # The independent border products of a diagonal subchart -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Relations Function Module
open scoped Classical

private theorem nonzero_sum {I R C S T : Type} [Fintype I] [Nonempty I]
    {A : Chart R C S T} {p : I → R} {q : I → C} (good : valid A) (diag : independent A p q) :
    (∑ i, outer A (p i) (q i)) ≠ 0 := by
  intro zero
  have ip : Injective p := by
    intro i j eq
    by_contra ne
    have off := diag i j
    rw [ite_eq_right ne, eq, diag j j, ite_eq_left rfl] at off
    exact one_ne_zero off
  have iq : Injective q := by
    intro i j eq
    by_contra ne
    have off := diag i j
    rw [ite_eq_right ne, ← eq, diag i i, ite_eq_left rfl] at off
    exact one_ne_zero off
  have eval (x : Bits I) : evaluate (pick A p q).entry x = x := by
    funext j
    change (∑ i, x i * A.entry (p i) (q j)) = x j
    rw [Fintype.sum_eq_single j]
    · rw [diag, ite_eq_left rfl, mul_one]
    intro i ne
    rw [diag, ite_eq_right ne, mul_zero]
  refine good p q ip iq ⟨inferInstance, rfl, fun x h ↦ (eval x).symm.trans h, ?_⟩
  intro t
  refine ⟨fun j ↦ A.feed (q j) t, eval _, ?_⟩
  funext s
  have eq := congrFun zero (t, s)
  rw [Finset.sum_apply] at eq
  exact eq

theorem diagonal :
    open Finset Matrix Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {I R C S T : Type} [Fintype I] (A : Chart R C S T) (p : I → R) (q : I → C),
      valid A → independent A p q → LinearIndependent (ZMod 2) (fun i ↦ outer A (p i) (q i)) := by
  intro I R C S T _ A p q good diag
  refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ ?_
  by_contra nz
  let D := support c
  have live : Nonempty ↥D := ⟨⟨i, nz⟩⟩
  have small : independent A (fun j : D ↦ p j.val) (fun j : D ↦ q j.val) := by
    intro j k
    by_cases eq : j = k
    · rw [diag, eq, ite_eq_left rfl, ite_eq_left rfl]
    rw [diag, ite_eq_right (mt Subtype.ext eq), ite_eq_right eq]
  apply nonzero_sum good small
  refine Eq.trans ?_ zero
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro j off
    have van : c j = 0 := by_contra fun ne ↦ off ⟨⟨j, ne⟩, rfl⟩
    rw [van, zero_smul]
  intro j
  have one := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (c j.val) j.property
  rw [one, one_smul]

theorem ferrers :
    open Finset Matrix Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} (A : Chart R C S T) (d : Bits T) (i j : R), valid A →
      A.out i = A.out j →
      supportAt A d i ⊆ supportAt A d j ∨ supportAt A d j ⊆ supportAt A d i := by
  intro R C S T A d i j good out
  by_contra! bad
  obtain ⟨c, ⟨fc, ic⟩, missJ⟩ := Set.not_subset.mp bad.1
  obtain ⟨e, ⟨fe, je⟩, missI⟩ := Set.not_subset.mp bad.2
  have bit : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  have jc : A.entry j c = 0 := bit _ (fun h ↦ missJ ⟨fc, h⟩)
  have ie : A.entry i e = 0 := bit _ (fun h ↦ missI ⟨fe, h⟩)
  let p (b : Bool) := if b then j else i
  let q (b : Bool) := if b then e else c
  have diag : independent A p q := by
    rintro (_ | _) (_ | _) <;> simp [p, q, ic, jc, ie, je]
  apply Bool.false_ne_true
  apply (diagonal A p q good diag).injective
  funext z
  change A.feed c z.1 * A.out i z.2 = A.feed e z.1 * A.out j z.2
  rw [fc, fe, out]

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # A zero total on constant responses makes a band silent -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Relations Function Matrix
open scoped Classical

private theorem evaluate_zero {R C : Type} [Fintype R] (f : R → Bits C) :
    evaluate f 0 = 0 := by
  funext j
  simp [evaluate]

theorem bandZero_of_differences (diff : (
    open Finset Module Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] (B : Band R C S T) {n : ℕ}
      (x : Bits (Fin (n+1) × R)) (i : Fin n),
      let y := evaluate (tile B (n+1)).entry x
      slice y i.castSucc + slice y i.succ =
        evaluate (rise B) (slice x i.castSucc) + evaluate (fall B) (slice x i.succ))) (last : (
    open Finset Module Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] (B : Band R C S T) {n : ℕ}
      (x : Bits (Fin (n+1) × R)),
      slice (evaluate (tile B (n+1)).entry x) (Fin.last n) =
        evaluate (rise B) (slice x (Fin.last n)) + evaluate B.upper (∑ i, slice x i))) (sum : (
    open Finset Module Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] (B : Band R C S T) {n : ℕ}
      (x : Bits (Fin n × R)),
      evaluate (tile B n).out x = evaluate B.middle.out (∑ i, slice x i))) :
    open Finset Module Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] [Fintype C] [Nonempty R] (B : Band R C S T)
      (t : ℕ), 0 < t → Fintype.card R = Fintype.card C → detects (rise B) →
      (∀ x : Bits (Fin t × R), (∀ i j, slice (evaluate (tile B t).entry x) i =
        slice (evaluate (tile B t).entry x) j) → (∑ i, slice x i) = 0) →
      obstruction (tile B t) := by
  intro R C S T _ _ _ B t pos size riseDet cancel
  obtain _ | n := t
  · exact (Nat.lt_irrefl _ pos).elim
  have det : detects (tile B (n+1)).entry := by
    intro x zero
    have total := cancel x (by rw [zero]; exact fun _ _ ↦ rfl)
    have vanish (i : Fin (n+1)) : slice x i = 0 := by
      induction i using Fin.reverseInduction
      · apply riseDet
        have eq := last B x
        rw [zero, total, evaluate_zero, add_zero] at eq
        exact eq.symm
      rename_i j ih
      apply riseDet
      have eq := diff B x j
      dsimp only at eq
      rw [zero, ih, evaluate_zero, add_zero] at eq
      exact eq.symm.trans (zero_add (0 : Bits C))
    funext p
    exact congrFun (vanish p.1) p.2
  have sq : Fintype.card (Fin (n+1) × R) = Fintype.card (Fin (n+1) × C) := by
    rw [Fintype.card_prod, Fintype.card_prod, size]
  have inj : Injective (evaluate (tile B (n+1)).entry) := by
    intro x y same
    apply sub_eq_zero.mp
    apply det
    change (x-y) ᵥ* of (tile B (n+1)).entry = 0
    rw [sub_vecMul]
    exact sub_eq_zero.mpr same
  have onto : Surjective (evaluate (tile B (n+1)).entry) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj, by simp [Bits, size]⟩).2
  refine ⟨inferInstance, sq, det, ?_⟩
  intro t
  obtain ⟨x, eq⟩ := onto (fun j ↦ (tile B (n+1)).feed j t)
  refine ⟨x, eq, ?_⟩
  rw [sum B x, cancel x (by rw [eq]; exact fun _ _ ↦ rfl), evaluate_zero]

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # Transposing a chart with silent boundary responses -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Relations Function Matrix
open scoped Classical

theorem pickValid :
    open Finset Module Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R C S T I J : Type} (A : Chart R C S T) (p : I → R) (q : J → C),
      valid A → Injective p → Injective q → valid (pick A p q) := by
  intro R C S T I J A p q good ip iq K L _ _ u v iu iv
  exact good (p ∘ u) (q ∘ v) (ip.comp iu) (iq.comp iv)

variable {R C S T : Type} [Fintype R] [Fintype C]

private theorem onto_eval {f : R → Bits C} (sq : Fintype.card R = Fintype.card C)
    (det : detects f) : Surjective (evaluate f) := by
  have inj : Injective (evaluate f) := by
    intro x y same
    apply sub_eq_zero.mp
    apply det
    change (x-y) ᵥ* of f = 0
    rw [sub_vecMul]
    exact sub_eq_zero.mpr same
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by simp [Bits,sq]⟩).2

private theorem pair_eval (A : Chart R C S T) (x : Bits R) (y : Bits C) :
    evaluate A.entry x ⬝ᵥ y = x ⬝ᵥ evaluate (transposeChart A).entry y := by
  change (x ᵥ* of A.entry) ⬝ᵥ y = _
  rw [← dotProduct_mulVec]
  exact congrArg (x ⬝ᵥ ·) (funext fun i ↦ dotProduct_comm (A.entry i) y)

/-- Pair each original silent solution with a solution of the transpose.
The same scalar tests the feed on one side and the output on the other. -/
theorem transposeObstruction :
    open Finset Module Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] [Fintype C] (A : Chart R C S T),
      obstruction A → obstruction (transposeChart A) := by
  rintro R C S T _ _ A ⟨live,sq,det,quiet⟩
  have dual : detects (transposeChart A).entry := by
    intro y zero
    apply dotProduct_eq_zero
    intro z
    obtain ⟨x,rfl⟩ := onto_eval sq det z
    rw [dotProduct_comm,pair_eval,zero,dotProduct_zero]
  refine ⟨(Fintype.card_pos_iff.mp (sq ▸ Fintype.card_pos)),sq.symm,dual,?_⟩
  intro s
  obtain ⟨y,eq⟩ := onto_eval sq.symm dual (fun i ↦ A.out i s)
  refine ⟨y,eq,?_⟩
  funext t
  obtain ⟨x,feed,zero⟩ := quiet t
  change y ⬝ᵥ (fun j ↦ A.feed j t) = 0
  rw [← feed,dotProduct_comm,pair_eval,eq]
  exact congrFun zero s

theorem transposeValid :
    open Finset Module Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} (A : Chart R C S T), valid A → valid (transposeChart A) := by
  intro R C S T A good I J _ _ p q ip iq bad
  exact good q p iq ip (transposeObstruction _ bad)

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # A circuit repeated over two periods is silent -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Relations Function
open scoped Classical

theorem bandZero :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R C S T : Type} [Fintype R] [Fintype C] [Nonempty R] (B : Band R C S T)
      (t : ℕ), 0 < t → Fintype.card R = Fintype.card C → detects (rise B) →
      (∀ x : Bits (Fin t × R), (∀ i j, slice (evaluate (tile B t).entry x) i =
        slice (evaluate (tile B t).entry x) j) → (∑ i, slice x i) = 0) →
      obstruction (tile B t) := bandZero_of_differences difference last total

variable {R S T : Type} [Fintype R] {B : Band R R S T} {p : Equiv.Perm R}

private theorem rise_eval (c : circuit B p) (x : Bits R) (j : R) :
    evaluate (rise B) x j = x j := by
  simp [evaluate, c.1]

private theorem fall_eval (c : circuit B p) (x : Bits R) (j : R) :
    evaluate (fall B) x j = x (p j) := by
  simp [evaluate, c.2]

private theorem next_slice (c : circuit B p) {n : ℕ} (x : Bits (Fin n × R))
    (same : ∀ i j, slice (evaluate (tile B n).entry x) i =
      slice (evaluate (tile B n).entry x) j) (i : ℕ) (hi : i+1 < n) (j : R) :
    slice x ⟨i+1,hi⟩ (p j) = slice x ⟨i,by omega⟩ j := by
  cases n with
  | zero => omega
  | succ n =>
    let a : Fin n := ⟨i,by omega⟩
    have h := congrFun (difference B x a) j
    rw [same a.castSucc a.succ, Pi.add_apply, Pi.add_apply, rise_eval c, fall_eval c,
      CharTwo.add_self_eq_zero] at h
    exact add_left_cancel (h.symm.trans (CharTwo.add_self_eq_zero (slice x a.castSucc j)).symm)

private theorem iterate_slice (c : circuit B p) {n : ℕ} (x : Bits (Fin n × R))
    (same : ∀ i j, slice (evaluate (tile B n).entry x) i =
      slice (evaluate (tile B n).entry x) j) (i k : ℕ) (hi : i+k < n) (j : R) :
    slice x ⟨i+k,hi⟩ (p^[k] j) = slice x ⟨i,by omega⟩ j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (next_slice c x same (i+k) hi _).trans (ih (by omega))

theorem circuitZero :
    open Finset Matrix Module Binary Cap Saturation in
    open Block PairRepair Strip Replication in
    ∀ {R S T : Type} [Fintype R] [Nonempty R] (B : Band R R S T) (p : Equiv.Perm R)
      (k : ℕ), 0 < k → (∀ i, p^[k] i = i) → circuit B p → obstruction (tile B (k+k)) := by
  intro R S T _ _ B p k pos period c
  apply bandZero B (k+k) (by omega) rfl
  · intro x hx
    funext j
    exact (rise_eval c x j).symm.trans (congrFun hx j)
  intro x same
  have half (i : Fin k) : slice x (Fin.natAdd k i) = slice x (Fin.castAdd k i) := by
    funext j
    have h := iterate_slice c x same i.val k (by omega) j
    have idx : (⟨i.val+k,by omega⟩ : Fin (k+k)) = Fin.natAdd k i :=
      Fin.ext (Nat.add_comm i.val k)
    rw [period j, idx] at h
    exact h
  rw [Fin.sum_univ_add]
  simp_rw [half]
  exact CharTwo.add_self_eq_zero _

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # The canonical chart of a uniquely specified terminal minor -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

/-- Contract the rows in D and use B as a basis on the terminals A. -/
structure Frame (U : Space I) (A D B : Set I) (v : I → Bits I) : Prop where
  away : Disjoint D A
  terminals : B ⊆ A
  basis : IdentityRows U (D ∪ B) v

def present (A D B : Set I) (v : I → Bits I) : Chart D ↥((D ∪ A)ᶜ : Set I) A B :=
  ⟨fun i j ↦ v i.val j.val,fun i j ↦ v i.val j.val,fun j t ↦ v t.val j.val⟩

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # Extending the indispensable pins to a chart using only terminals -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Relations Block PairRepair Strip Binary
open scoped Classical

theorem freeRows :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {I : Type} [Fintype I] (U : Space I) (A D : Set I),
      uniqueOn U A Aᶜ D → onto U D := by
  intro I _ U A D unique
  apply (onUnits U D).mpr
  intro i hi
  have live : ∃ x ∈ center U (D \ {i}), x i ≠ 0 := by
    by_contra! zero
    have eq : center U (D \ {i}) = center U D := by
      refine le_antisymm ?_ (cut_sub le_rfl Set.sdiff_subset)
      intro x hx
      obtain ⟨mem, pin⟩ := mem_cut.mp hx
      refine mem_cut.mpr ⟨mem, ?_⟩
      intro j hj
      by_cases e : j = i
      · exact e.symm ▸ zero x hx
      exact pin _ ⟨hj, e⟩
    have same := unique.2 (D \ {i}) (Set.sdiff_subset.trans unique.1) (by rw [response, eq]; rfl)
    have hit : i ∈ D \ {i} := same.symm ▸ hi
    exact hit.2 rfl
  obtain ⟨x, hx, nz⟩ := live
  obtain ⟨mem, pin⟩ := mem_cut.mp hx
  refine ⟨x, mem, fun j hj ↦ ?_⟩
  by_cases e : j = i
  · rw [ite_eq_left e, e]
    exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ nz
  rw [ite_eq_right e]
  exact pin _ ⟨hj, e⟩

theorem seesTerminals :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {I : Type} (U : Space I) (A D : Set I),
      uniqueOn U A Aᶜ D → sees U (D ∪ A) := by
  intro I U A D unique x hx zero
  funext i
  change x i = 0
  by_contra nz
  have one := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ nz
  have fresh : i ∉ D := fun h ↦ nz (zero i (.inl h))
  have off : i ∉ A := fun h ↦ nz (zero i (.inr h))
  have eq : response U (insert i D) A = response U D A := by
    refine le_antisymm (project_mono (cut_sub le_rfl (Set.subset_insert _ _)) A) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨mem, pin⟩ := mem_cut.mp hy
    refine ⟨y - y i • x, mem_cut.mpr ⟨U.sub_mem mem (U.smul_mem _ hx), ?_⟩, ?_⟩
    · rintro j (rfl | hj)
      · simp [one]
      simp [pin j hj, zero j (.inl hj)]
    funext j
    simp [zero j.val (.inr j.property)]
  have same := unique.2 (insert i D) (Set.insert_subset off unique.1) eq
  exact fresh (same ▸ Set.mem_insert i D)

theorem findFrame :
    open Finset Matrix Module Function Cap Saturation in
    open Replication in
    ∀ {I : Type} [Fintype I] (U : Space I) (A D : Set I),
      uniqueOn U A Aᶜ D → ∃ B v, Frame U A D B v := by
  intro I _ U A D unique
  obtain ⟨B, sub, _, basis⟩ := thinList U D A (freeRows U A D unique) (seesTerminals U A D unique)
  choose! v mem unit using (onUnits U (D ∪ B)).mp basis.2
  exact ⟨B, v, Set.disjoint_left.mpr (fun _ h ↦ unique.1 h), sub, basis,
    fun i hi ↦ ⟨mem i hi, unit i hi⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # Changing pins in the terminal chart -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def exchange (D : Set I) (p : R → I) (q : C → I) := (D \ Set.range p) ∪ Set.range q

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # The response depends only on the terminal parts of the surviving unit rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

theorem keepOutput :
    ∀ {I : Type} [Fintype I] (U : Space I) (A D B P : Set I) (v : I → Bits I),
      Frame U A D B v → sees U (P ∪ B) →
      (∀ i ∈ B, ∃ y ∈ center U P, ∀ j ∈ A, y j = v i j) →
      response U P A = response U D A := by
  intro I _ U A D B P v frame detect lift
  choose! y mem eq using lift
  have free := frame.basis
  have unit (i) (hi : i ∈ B) : release (center U P) B i (y i) := by
    refine ⟨mem i hi,?_⟩
    intro j hj
    exact (eq i hi j (frame.terminals hj)).trans ((free.2 i (.inr hi)).2 j (.inr hj))
  have idn : IdentityRows (center U P) B y := by
    refine ⟨⟨?_,(onUnits _ _).mpr (fun i hi ↦ ⟨_,unit i hi⟩)⟩,unit⟩
    intro x hx zero
    obtain ⟨inU,pins⟩ := mem_cut.mp hx
    apply detect x inU
    rintro i (pin|base)
    · exact pins i pin
    exact zero i base
  have first := (rowsSection _ _ _ idn B Set.Subset.rfl).1
  rw [Set.sdiff_self,cut_empty] at first
  have second := (rowsSection _ _ _ free B Set.subset_union_right).1
  have diff : (D ∪ B) \ B = D := by
    rw [Set.union_sdiff_right]
    exact Set.Subset.antisymm Set.sdiff_subset (fun _ hd ↦
      ⟨hd,fun hb ↦ Set.disjoint_left.mp frame.away hd (frame.terminals hb)⟩)
  rw [diff] at second
  rw [response,response,← first,← second,project,project,map_rows,map_rows]
  unfold rows
  congr 1
  exact Set.image_congr (fun i hi ↦ funext fun j ↦ eq i hi j.val j.property)

theorem presentValid_of_exchange (read : (
    ∀ {I R C : Type} [Fintype I] [Fintype R] [Fintype C]
      (U : Space I) (A D B : Set I) (v : I → Bits I)
      (p : R → D) (q : C → ↥((D ∪ A)ᶜ : Set I)),
      Frame U A D B v → Injective p → Injective q →
      obstruction (pick (present A D B v) p q) →
      let D' := exchange D (Subtype.val ∘ p) (Subtype.val ∘ q)
      sees U (D' ∪ B))) (lift : (
    ∀ {I R C : Type} [Fintype I] [Fintype R] [Fintype C]
      (U : Space I) (A D B : Set I) (v : I → Bits I)
      (p : R → D) (q : C → ↥((D ∪ A)ᶜ : Set I)),
      Frame U A D B v → Injective p → Injective q →
      obstruction (pick (present A D B v) p q) →
      let D' := exchange D (Subtype.val ∘ p) (Subtype.val ∘ q)
      ∀ i ∈ B, ∃ y ∈ center U D', ∀ j ∈ A, y j = v i j)) :
    ∀ {I : Type} [Fintype I] (U : Space I) (A D B : Set I) (v : I → Bits I),
      uniqueOn U A Aᶜ D → Frame U A D B v → valid (present A D B v) := by
  intro I _ U A D B v unique frame R C _ _ p q one inj bad
  let P := exchange D (Subtype.val ∘ p) (Subtype.val ∘ q)
  have eq : response U P A = response U D A :=
    keepOutput U A D B P v frame (read U A D B v p q frame one inj bad)
      (lift U A D B v p q frame one inj bad)
  have sub : P ⊆ Aᶜ := by
    rintro i (keep|⟨j,rfl⟩)
    · exact unique.1 keep.1
    exact fun ha ↦ (q j).property (.inr ha)
  have same := unique.2 P sub eq
  obtain ⟨i⟩ := bad.1
  have hi : (p i).val ∈ P := same.symm ▸ (p i).property
  rcases hi with stay | ⟨j,eq⟩
  · exact stay.2 ⟨i,rfl⟩
  apply (q j).property
  left
  change (q j).val = _ at eq
  rw [eq]
  exact (p i).property

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # Exchanging pivot rows for silent columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Relations Block PairRepair Function Finset
open scoped Classical

variable {I R : Type} [Fintype R] {U : Space I} {A D B : Set I} {v : I → Bits I}

private def comb (v : I → Bits I) (p : R → D) (x : Bits R) : Bits I :=
  ∑ r, x r • v (p r).val

private theorem at_comb (v : I → Bits I) (p : R → D) (x : Bits R) (i : I) :
    comb v p x i = ∑ r, x r * v (p r).val i := by
  rw [comb, Finset.sum_apply]
  rfl

private theorem comb_mem (fr : Frame U A D B v) (p : R → D) (x : Bits R) :
    comb v p x ∈ U :=
  U.sum_mem (fun r _ ↦ U.smul_mem _ (fr.basis.2 _ (.inl (p r).property)).1)

private theorem comb_off (fr : Frame U A D B v) (p : R → D) (x : Bits R)
    {i : I} (hi : i ∈ D ∪ B) (off : i ∉ Set.range (Subtype.val ∘ p)) :
    comb v p x i = 0 := by
  rw [at_comb]
  apply Finset.sum_eq_zero
  intro r _
  have ne : i ≠ (p r).val := fun eq ↦ off ⟨r,eq.symm⟩
  rw [(fr.basis.2 _ (.inl (p r).property)).2 i hi, ite_eq_right ne, mul_zero]

private theorem comb_on (fr : Frame U A D B v) (p : R → D) (x : Bits R)
    (inj : Injective p) (s : R) : comb v p x (p s).val = x s := by
  rw [at_comb, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · rw [(fr.basis.2 _ (.inl (p s).property)).2 _ (.inl (p s).property), ite_eq_left rfl, mul_one]
  intro r _ ne
  have diff : (p s).val ≠ (p r).val := fun eq ↦ ne (inj (Subtype.ext eq.symm))
  rw [(fr.basis.2 _ (.inl (p r).property)).2 _ (.inl (p s).property), ite_eq_right diff, mul_zero]

theorem enter :
    open Matrix Module Binary Cap Saturation in
    open Strip Replication in
    ∀ {I R C : Type} [Fintype I] [Fintype R] [Fintype C]
      (U : Space I) (A D B : Set I) (v : I → Bits I)
      (p : R → D) (q : C → ↥((D ∪ A)ᶜ : Set I)),
      Frame U A D B v → Injective p → Injective q →
      obstruction (pick (present A D B v) p q) →
      let D' := exchange D (Subtype.val ∘ p) (Subtype.val ∘ q)
      sees U (D' ∪ B) := by
  intro I R C _ _ _ U A D B v p q fr inj _ obs D' x hx vanish
  let w := fun r ↦ x (p r).val
  have eq : x = comb v p w := by
    apply fr.basis.1.1.agree hx (comb_mem fr p w)
    intro i hi
    by_cases hit : i ∈ Set.range (Subtype.val ∘ p)
    · obtain ⟨r,rfl⟩ := hit
      exact (comb_on fr p w inj r).symm
    rw [comb_off fr p w hi hit]
    apply vanish
    exact hi.elim (fun hd ↦ .inl (.inl ⟨hd, hit⟩)) Or.inr
  have zero : w = 0 := by
    apply obs.2.2.1
    funext c
    have h := vanish (q c).val (.inl (.inr ⟨c,rfl⟩))
    rw [eq, at_comb] at h
    exact h
  rw [eq, zero]
  simp [comb]

theorem cancel :
    open Matrix Module Binary Cap Saturation in
    open Strip Replication in
    ∀ {I R C : Type} [Fintype I] [Fintype R] [Fintype C]
      (U : Space I) (A D B : Set I) (v : I → Bits I)
      (p : R → D) (q : C → ↥((D ∪ A)ᶜ : Set I)),
      Frame U A D B v → Injective p → Injective q →
      obstruction (pick (present A D B v) p q) →
      let D' := exchange D (Subtype.val ∘ p) (Subtype.val ∘ q)
      ∀ i ∈ B, ∃ y ∈ center U D', ∀ j ∈ A, y j = v i j := by
  intro I R C _ _ _ U A D B v p q fr _ _ obs D' i hi
  obtain ⟨w,hit,silent⟩ := obs.2.2.2 (⟨i,hi⟩ : B)
  refine ⟨v i - comb v p w, mem_cut.mpr
    ⟨U.sub_mem (fr.basis.2 i (.inr hi)).1 (comb_mem fr p w), ?_⟩, ?_⟩
  · rintro j (⟨hd,off⟩ | ⟨c,rfl⟩)
    · have ne : j ≠ i := fun eq ↦ Set.disjoint_left.mp fr.away hd (eq.symm ▸ fr.terminals hi)
      rw [Pi.sub_apply, comb_off fr p w (.inl hd) off,
        (fr.basis.2 i (.inr hi)).2 j (.inl hd), ite_eq_right ne, sub_zero]
    rw [Pi.sub_apply, sub_eq_zero, at_comb]
    exact (congrFun hit c).symm
  intro j hj
  have hz : comb v p w j = 0 := (at_comb v p w j).trans (congrFun silent ⟨j,hj⟩)
  rw [Pi.sub_apply, hz, sub_zero]

end GroupOptimization.DeltaModularIP.Shared.Border

end

/-! # Zero padding and restoration of border labels -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Binary Module Relations Block PairRepair
open scoped Classical

variable {I : Type} [Fintype I]

/-- On every shore the discarded labels contribute no rank. -/
private theorem shore (U : Space I) (S X : Set I) (off : ∀ x ∈ U, zeroOn Sᶜ x) :
    finrank (ZMod 2) (project U X) ≤
      finrank (ZMod 2) (project (project U S) (Subtype.val ⁻¹' X)) := by
  let T : Set S := Subtype.val ⁻¹' X
  let pad : Bits T →ₗ[ZMod 2] Bits X := LinearMap.pi fun i ↦
    if hi : i.val ∈ S then LinearMap.proj (⟨⟨i.val,hi⟩,i.property⟩ : T) else 0
  have sub : project U X ≤ (project (project U S) T).map pad := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    funext i
    by_cases hi : i.val ∈ S
    · simp [pad,hi]
    simp [pad,hi,off x hx i hi]
  exact (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)

private theorem cut (U : Space I) (S X : Set I) (off : ∀ x ∈ U, zeroOn Sᶜ x) :
    cutOrder U X ≤ cutOrder (project U S) (Subtype.val ⁻¹' X) := by
  rw [cutOrder,cutOrder,← Set.preimage_compl]
  exact (Nat.sub_le_sub_right (Nat.add_le_add (shore U S X off) (shore U S Xᶜ off)) _).trans
    (Nat.sub_le_sub_left (finrank_project_le U S) _)

theorem padZero :
    open Finset Matrix Function Cap Saturation in
    open Strip Replication in
    ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I),
      (∀ x ∈ U, zeroOn A x) → linearWidth U ≤ linearWidth (project U Aᶜ) := by
  intro I _ U A zero
  let S := Aᶜ
  have off : ∀ x ∈ U, zeroOn Sᶜ x := by simpa [S]
  obtain ⟨e,low⟩ := linearAtMost_linearWidth (project U S)
  let decomp := Equiv.Set.sumCompl S
  let f := decomp.symm.trans ((Equiv.sumCongr e (Fintype.equivFin ↥(Sᶜ))).trans finSumFinEquiv)
  have agree (i : S) : (f i.val).val = (e i).val := by
    change (f (decomp (Sum.inl i))).val = _
    simp only [f,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  obtain ⟨g,order⟩ := exists_prefix_order f f.injective
  refine (linearWidth_le_iff U).mpr ⟨g,fun k ↦ ?_⟩
  obtain ⟨l,hl⟩ := order k
  have eq : (Subtype.val : S → I) ⁻¹' {i | (g i).val < k} = {i | (e i).val < l} := by
    ext i
    change (g i.val).val < k ↔ (e i).val < l
    rw [hl,agree]
  apply (cut U S _ off).trans
  rw [eq]
  exact low l

theorem restoreWidth :
    open Finset Matrix Function Cap Saturation in
    open Strip Replication in
    ∀ {I : Type} [Fintype I] (U : Space I) (A B : Set I),
      B ⊆ A → linearWidth U ≤ linearWidth (project (center U B) Aᶜ) + 2*A.ncard := by
  intro I _ U A B sub
  let W := keep (center U B) Aᶜ
  have zero : ∀ x ∈ W, zeroOn A x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Wing.mem_keep_iff.mp hx
    exact fun i hi ↦ Set.indicator_of_notMem (show i ∉ Aᶜ from fun out ↦ out hi) _
  have common : center U A ≤ U ⊓ W := by
    intro x hx
    refine ⟨cut_le _ _ hx,Wing.mem_keep_iff.mpr ⟨x,cut_sub le_rfl sub hx,?_⟩⟩
    funext i
    by_cases hi : i ∈ Aᶜ
    · exact Set.indicator_of_mem hi x
    exact (Set.indicator_of_notMem hi x).trans ((mem_cut.mp hx).2 i (by simpa using hi)).symm
  have rank : finrank (ZMod 2) W ≤ finrank (ZMod 2) U := by
    rw [show W = cutSum Aᶜ (project (center U B) Aᶜ) ⊥ from rfl,finrank_cutSum,
      finrank_bot,add_zero]
    exact (finrank_project_le _ _).trans (Submodule.finrank_mono (cut_le _ _))
  have small : distance U W ≤ A.ncard := by
    rw [distance,max_eq_left rank,Nat.sub_le_iff_le_add,add_comm A.ncard]
    exact (sectionRank U A).trans (Nat.add_le_add_right (Submodule.finrank_mono common) _)
  have width := padZero W A zero
  rw [show project W Aᶜ = project (center U B) Aᶜ from
    Wing.Cost.keep_project _ Set.Subset.rfl] at width
  obtain ⟨e,low⟩ := linearAtMost_linearWidth W
  refine (linearWidth_le_iff U).mpr ⟨e,fun k ↦ ?_⟩
  exact (cutOrder_le_add_two_mul_distance U W _).trans
    (Nat.add_le_add ((low k).trans width) (Nat.mul_le_mul_left _ small))

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # The normalized chart after pinning the terminal basis -/

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Relations Block PairRepair Replication Binary Function
open scoped Classical

theorem removeBorder :
    open Finset Matrix Module Cap Saturation in
    open Strip in
    ∀ {I : Type} [Fintype I] (U : Space I) (A D B : Set I) (v : I → Bits I),
      Frame U A D B v →
      ∃ p : (↥D ⊕ ↥((D ∪ A)ᶜ : Set I)) ≃ ↥(Aᶜ : Set I),
        normalized (present A D B v) = copies (project (center U B) Aᶜ) p := by
  intro I _ U A D B v frame
  let C := (D ∪ A)ᶜ
  let readIndex : (↥D ⊕ ↥C) → ↥(Aᶜ : Set I) := Sum.elim
    (fun i ↦ ⟨i.val, Set.disjoint_left.mp frame.away i.property⟩)
    (fun j ↦ ⟨j.val, fun h ↦ j.property (.inr h)⟩)
  have bij : Bijective readIndex := by
    constructor
    · rintro (i | j) (l | t) eq
      · have same : i.val = l.val := congrArg (Subtype.val : ↥(Aᶜ : Set I) → I) eq
        exact congrArg Sum.inl (Subtype.ext same)
      · have same : i.val = t.val := congrArg Subtype.val eq
        exact (t.property (.inl (same ▸ i.property))).elim
      · have same : l.val = j.val := congrArg Subtype.val eq.symm
        exact (j.property (.inl (same ▸ l.property))).elim
      have same : j.val = t.val := congrArg (Subtype.val : ↥(Aᶜ : Set I) → I) eq
      exact congrArg Sum.inr (Subtype.ext same)
    intro i
    by_cases h : i.val ∈ D
    · exact ⟨.inl ⟨i.val, h⟩, rfl⟩
    exact ⟨.inr ⟨i.val, fun mem ↦ mem.elim h i.property⟩, rfl⟩
  let p := Equiv.ofBijective readIndex bij
  refine ⟨p, ?_⟩
  obtain ⟨sectionEq, square⟩ := rowsSection U _ v frame.basis D Set.subset_union_left
  have diff : (D ∪ B) \ D = B := by
    ext i
    exact ⟨fun h ↦ h.1.resolve_left h.2,
      fun h ↦ ⟨.inr h, Set.disjoint_right.mp frame.away (frame.terminals h)⟩⟩
  rw [diff] at sectionEq
  rw [← sectionEq]
  have spec := displaySpec ⊤ (Exterior.rowMap (present A D B v).entry)
  have inside : copies (project (rows v D) Aᶜ) p ≤ normalized (present A D B v) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine (spec.2.2.2 _).mpr ⟨Submodule.mem_top, ?_⟩
    funext j
    exact rowsLinear U _ v frame.basis D Set.subset_union_left x hx j.val
  refine le_antisymm ?_ inside
  intro y hy
  obtain ⟨x, hx, eq⟩ := square.1.2 (fun i ↦ if hi : i ∈ D then y (.inl ⟨i, hi⟩) else 0)
  let z := read (ZMod 2) p (restrictCoords (ZMod 2) Aᶜ x)
  have hz : z ∈ copies (project (rows v D) Aᶜ) p := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have same : phys D C z = phys D C y := by
    funext i
    change x i.val = y (.inl i)
    simpa only [dite_eq_left i.property] using eq i.val i.property
  exact (spec.1 (inside hz) hy same) ▸ hz

end GroupOptimization.DeltaModularIP.Shared.Border

/-! # Bounding the width of a uniquely labelled minor by the chart theorem -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

theorem presentValid :
    ∀ {I : Type} [Fintype I] (U : Space I) (A D B : Set I) (v : I → Bits I),
      uniqueOn U A Aᶜ D → Frame U A D B v → valid (present A D B v) := presentValid_of_exchange enter cancel

theorem chartWidth :
    ∀ {I : Type} [Fintype I] (U : Space I) (A D B : Set I) (v : I → Bits I),
      Frame U A D B v → linearWidth U ≤ linearWidth (normalized (present A D B v)) + 2*A.ncard := by
  intro I _ U A D B v frame
  obtain ⟨p,eq⟩ := removeBorder U A D B v frame
  rw [eq,linearWidth_equiv]
  exact restoreWidth U A B frame.terminals

theorem uniqueFromChart :
    Bounded → UniqueWidth := by
  intro charts h pos
  obtain ⟨w,bound⟩ := charts h (by omega)
  refine ⟨w+2*h,?_⟩
  intro I _ U A D _ small unique
  obtain ⟨B,v,frame⟩ := findFrame U A D unique
  have side : Fintype.card A ≤ h := by simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using small
  have other : Fintype.card B ≤ h := by
    simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using (Set.ncard_le_ncard frame.terminals).trans small
  exact (chartWidth U A D B v frame).trans (Nat.add_le_add
    (bound _ side other (presentValid U A D B v unique frame)) (Nat.mul_le_mul_left _ small))

end GroupOptimization.DeltaModularIP.Shared.Border

end
