import GroupOptimization.DeltaModularIP.Shared.Alignment.Twins
import GroupOptimization.DeltaModularIP.Shared.Console.Program

/-! # Two and three contacts with the same column -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def hit (P : Board n Empty C S T) (c : C) (i : Fin (n+1)) :=
  P.jump (.inl i) c = 1

end GroupOptimization.DeltaModularIP.Shared.Exchange

end

/-! # Exchanging two site values by reading the same column twice -/

namespace GroupOptimization.DeltaModularIP.Shared.Exchange

open Console

theorem tripleOf (read : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (x : Bits R) (z : Bits T) (a b : Bits R) (c : C) (i j : R), i ≠ j →
      P.jump i c = 1 → P.jump j c = 1 → value P o x z a c = 0 → value P o x z b c = 0 →
      (∀ r, P.jump r c = 1 → r ≠ i → r ≠ j → b r = a r) → a i + b i = a j + b j)) (slide : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
      (q : Fin n → C), path (road P q) → ∀ (i j : Fin (n+1)), i ≤ j →
      performs P (start P q) (fun _ _ a b ↦ sites b i = sites a j ∧
        ∀ t, t < i ∨ j ≤ t → sites b t = sites a t))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
      (q : Fin n → C), path (road P q) → ∀ (c : C) (i j k : Fin (n+1)), i < j → j < k →
      hit P c i → hit P c j → hit P c k → (∀ t, i < t → t < j → ¬hit P c t) →
      moves P (start P q) (exchanged i k i j i j) := by
  intro n C S T _ P q path c i j k ij jk hi hj hk gap
  apply Console.weaken (Console.seq (program P (start P q) (.inl k) c hk)
    (Console.seq (slide P q path i j ij.le) (program P (start P q) (.inl j) c hj)))
  rintro x z a b ⟨w,⟨save,first⟩,v,⟨moved,fixed⟩,finish,last⟩
  have before (t) (ne : t ≠ k) : sites w t = sites a t := save (.inl t) (by simp [ne])
  have after (t) (ne : t ≠ j) : sites b t = sites v t := finish (.inl t) (by simp [ne])
  have off (t) (ne : t ≠ j) (out : t < i ∨ j ≤ t) : sites b t = sites w t :=
    (after t ne).trans (fixed t out)
  have eq : sites w i + sites b i = sites w j + sites b j := by
    apply read P (start P q) x z w b c (.inl i) (.inl j) (by simp [ij.ne]) hi hj first last
    rintro (t | e) contact ni nj
    · simp only [ne_eq, Sum.inl.injEq] at ni nj
      apply off t nj
      by_contra! inside
      exact gap t (lt_of_le_of_ne inside.1 (Ne.symm ni)) inside.2 contact
    · exact e.elim
  have put : sites b i = sites w j := (after i ij.ne).trans moved
  rw [put, add_comm (sites w i)] at eq
  refine ⟨Subsingleton.elim _ _,fun _ ↦ ⟨put.trans (before j jk.ne),?_,?_⟩⟩
  · exact (add_left_cancel eq).symm.trans (before i (ij.trans jk).ne)
  · intro t outside
    exact (off t (by omega) (by omega)).trans (before t (by omega))

theorem pairOf (read : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (x : Bits R) (z : Bits T) (a b : Bits R) (c : C) (i j : R), i ≠ j →
      P.jump i c = 1 → P.jump j c = 1 → value P o x z a c = 0 → value P o x z b c = 0 →
      (∀ r, P.jump r c = 1 → r ≠ i → r ≠ j → b r = a r) → a i + b i = a j + b j)) (slide : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
      (q : Fin n → C), path (road P q) → ∀ (i j : Fin (n+1)), i ≤ j →
      performs P (start P q) (fun _ _ a b ↦ sites b i = sites a j ∧
        ∀ t, t < i ∨ j ≤ t → sites b t = sites a t))) :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Timed Signal Wiring in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
      (q : Fin n → C), path (road P q) → ∀ (c : C) (l i j k : Fin (n+1)), l < i → i < j → j < k →
      hit P c i → hit P c k → (∀ t, l ≤ t → t ≤ j → t ≠ i → ¬hit P c t) →
      moves P (start P q) (exchanged l k i j l i) := by
  intro n C S T _ P q path c l i j k li ij jk hi hk gap
  apply Console.weaken (Console.seq (program P (start P q) (.inl k) c hk)
    (Console.seq (slide P q path l j (li.trans ij).le) (program P (start P q) (.inl i) c hi)))
  rintro x z a b ⟨w,⟨save,first⟩,v,⟨moved,fixed⟩,finish,last⟩
  have before (t) (ne : t ≠ k) : sites w t = sites a t := save (.inl t) (by simp [ne])
  have after (t) (ne : t ≠ i) : sites b t = sites v t := finish (.inl t) (by simp [ne])
  have off (t) (ne : t ≠ i) (out : t < l ∨ j ≤ t) : sites b t = sites w t :=
    (after t ne).trans (fixed t out)
  have eq : sites w i + sites b i = sites w k + sites b k := by
    apply read P (start P q) x z w b c (.inl i) (.inl k) (by simp [(ij.trans jk).ne])
      hi hk first last
    rintro (t | e) contact ni nk
    · simp only [ne_eq, Sum.inl.injEq] at ni
      apply off t ni
      by_contra! inside
      exact gap t inside.1 inside.2.le ni contact
    · exact e.elim
  rw [off k (ij.trans jk).ne' (.inr jk.le), CharTwo.add_self_eq_zero] at eq
  have get : sites b i = sites w i :=
    (by decide : ∀ a b : ZMod 2, a+b = 0 → b = a) _ _ eq
  refine ⟨Subsingleton.elim _ _,fun _ ↦ ⟨?_,get.trans (before i (ij.trans jk).ne),?_⟩⟩
  · exact ((after l li.ne).trans moved).trans (before j jk.ne)
  · intro t outside
    exact (off t (by omega) (by omega)).trans (before t (by omega))

end GroupOptimization.DeltaModularIP.Shared.Exchange

/-! # Restricting a two-way line to a finite interval -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def positions (d : ℤ) (i : Fin n) := d + i.val

def portion (A : Data R C S T) (p : ℤ → R) (e : E → R) (d : ℤ) (n : ℕ) :
    Board n E C S T :=
  sub A (Sum.elim (p ∘ positions d) e) id

def columns (q : ℤ → C) (d : ℤ) (n : ℕ) : Fin n → C := q ∘ positions d

end GroupOptimization.DeltaModularIP.Shared.Exchange

end

/-! # Transferring a finite contact bound to an integer line -/

namespace GroupOptimization.DeltaModularIP.Shared.Exchange

open Timed Console

theorem sectionLine :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Signal Wiring GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {R C S T E : Type} (A : Data R C S T) (p : ℤ → R) (q : ℤ → C) (e : E → R),
      admissible A → line A p q → ∀ d n, admissible (portion A p e d n) ∧
        path (road (portion A p e d n) (columns q d n)) := by
  intro R C S T E A p q e good line d n
  refine ⟨Timed.restrict A (Sum.elim (p ∘ positions d) e) id good, ?_⟩
  intro i j
  change A.jump (p (positions d i)) (q (positions d j)) =
    if i = j.castSucc ∨ i = j.succ then 1 else 0
  have test := line (positions d i) (positions d j)
  simp only [positions] at test
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split
  · exact test.mpr (by omega)
  · exact ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_right
      (fun one ↦ by have := test.mp one; omega)

theorem window :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Signal Wiring GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ (b : ℕ) (x y : ℤ), x ≤ y → ∃ (d : ℤ) (n : ℕ) (i j : Fin (n+1)),
      positions d i = x ∧ positions d j = y ∧ room b i j := by
  intro b x y le
  refine ⟨x - b, b + (y-x).toNat + b, ⟨b, by omega⟩, ⟨b + (y-x).toNat, by omega⟩, ?_⟩
  simp only [positions, room]
  omega

theorem contactBoundOf (finite : (
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Relations Border Signal Wiring GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {S T : Type} [Fintype S] [Fintype T], ∃ b : ℕ,
      ∀ {n : ℕ} {C : Type} (P : Board n Empty C S T) (q : Fin n → C),
        admissible P → path (road P q) → ∀ (c : C) (i j : Fin (n+1)),
        room b i j → hit P c i → hit P c j → j.val ≤ i.val+1)) : Alignment.ContactBound := by
  intro R C S T _ _ A good p q line c i j hi hj
  obtain ⟨b, bound⟩ := finite (S := S) (T := T)
  have ordered (x y : ℤ) (le : x ≤ y) (first : A.jump (p x) c = 1)
      (last : A.jump (p y) c = 1) : y ≤ x + 1 := by
    obtain ⟨d, n, u, v, left, right, space⟩ := window b x y le
    obtain ⟨valid, path⟩ := sectionLine A p q Empty.elim good line d n
    rw [← left] at first
    rw [← right] at last
    have close := bound _ _ valid path c u v space first last
    unfold positions at left right
    omega
  rw [abs_le]
  rcases le_total i j with le | le
  · have := ordered i j le hi hj
    omega
  · have := ordered j i le hj hi
    omega

end GroupOptimization.DeltaModularIP.Shared.Exchange

/-! # Badly separated contacts yield a local exchange -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

theorem middle :
    ∀ {n : ℕ} (h : Fin n → Prop) (i k : Fin n), i.val+1 < k.val → h i → h k →
      ∀ l : Fin n, l.val+1 = i.val →
      (∃ a b, l ≤ a ∧ a < b ∧ b < k ∧ h a ∧ h b ∧ ∀ t, a < t → t < b → ¬h t) ∨
        ∃ j, i < j ∧ j < k ∧ ∀ t, l ≤ t → t ≤ j → t ≠ i → ¬h t := by
  intro n h i k sep hi _ l prev
  by_cases hl : h l
  · left
    exact ⟨l,i,le_rfl,by omega,by omega,hl,hi,by intros; omega⟩
  let j : Fin n := ⟨i.val+1,by omega⟩
  have step : j.val = i.val+1 := rfl
  by_cases hj : h j
  · left
    exact ⟨i,j,by omega,by omega,by omega,hi,hj,by intros; omega⟩
  right
  refine ⟨j,by omega,by omega,?_⟩
  intro t lo high ne
  rcases show t = l ∨ t = j by omega with rfl|rfl
  · exact hl
  · exact hj

theorem finiteOf (no : (
    open GroupOptimization.DeltaModularIP.Shared.Console in
    ∀ (S T : Type) [Fintype S] [Fintype T], ∃ k : ℕ,
      ∀ {n : ℕ} {E C : Type} [Fintype E] (P : Board n E C S T) (q : Fin n → C),
      admissible P → path (road P q) → ∀ l r i j u v,
        room k l r → occupied l r i j → occupied l r u v →
        ¬moves P (start P q) (exchanged l r i j u v))) (three : (
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
      (q : Fin n → C), path (road P q) → ∀ (c : C) (i j k : Fin (n+1)), i < j → j < k →
      hit P c i → hit P c j → hit P c k → (∀ t, i < t → t < j → ¬hit P c t) →
      moves P (start P q) (exchanged i k i j i j))) (two : (
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
      (q : Fin n → C), path (road P q) → ∀ (c : C) (l i j k : Fin (n+1)), l < i → i < j → j < k →
      hit P c i → hit P c k → (∀ t, l ≤ t → t ≤ j → t ≠ i → ¬hit P c t) →
      moves P (start P q) (exchanged l k i j l i))) :
    ∀ {S T : Type} [Fintype S] [Fintype T], ∃ b : ℕ,
      ∀ {n : ℕ} {C : Type} (P : Board n Empty C S T) (q : Fin n → C),
        admissible P → path (road P q) → ∀ (c : C) (i j : Fin (n+1)),
        room b i j → hit P c i → hit P c j → j.val ≤ i.val+1 := by
  intro S T _ _
  obtain ⟨b,stop⟩ := no S T
  refine ⟨b+1,?_⟩
  rintro n C P q valid path c i k ⟨left,right⟩ hi hk
  by_contra! sep
  let l : Fin (n+1) := ⟨i.val-1,by omega⟩
  have prev : l.val+1 = i.val := by dsimp [l]; omega
  rcases middle (hit P c) i k sep hi hk l prev with
    ⟨a,j,lo,aj,jk,ha,hj,clear⟩|⟨j,ij,jk,clear⟩
  · exact stop P q valid path a k a j a j ⟨by omega,by omega⟩
      ⟨le_rfl,aj,jk.le⟩ ⟨le_rfl,aj,jk.le⟩ (three P q path c a j k aj jk ha hj hk clear)
  · exact stop P q valid path l k i j l i ⟨by omega,by omega⟩
      ⟨by omega,ij,jk.le⟩ ⟨le_rfl,by omega,by omega⟩
      (two P q path c l i j k (by omega) ij jk hi hk clear)

end GroupOptimization.DeltaModularIP.Shared.Exchange

end

/-! # Comparing two cleared readings and sliding a site value -/

namespace GroupOptimization.DeltaModularIP.Shared.Exchange

open Finset Console Border
open scoped Classical

theorem reread :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Timed Signal Wiring in
    ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
      (x : Bits R) (z : Bits T) (a b : Bits R) (c : C) (i j : R), i ≠ j →
      P.jump i c = 1 → P.jump j c = 1 → value P o x z a c = 0 → value P o x z b c = 0 →
      (∀ r, P.jump r c = 1 → r ≠ i → r ≠ j → b r = a r) → a i + b i = a j + b j := by
  intro R C S T _ _ P o x z a b c i j ne left right first second fixed
  have eq := valueChange P o x z a b c
  rw [first, second, zero_add, evaluate, ← sum_subset (subset_univ ({i,j} : Finset R))] at eq
  · simp [ne, left, right] at eq
    exact (by decide : ∀ u v : ZMod 2, 0 = u + v → u = v) _ _ eq
  · intro r _ outside
    simp only [mem_insert, mem_singleton, not_or] at outside
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (P.jump r c) with zero | one
    · rw [zero, mul_zero]
    · rw [Pi.add_apply, fixed r one outside.1 outside.2, CharTwo.add_self_eq_zero, zero_mul]

theorem slide :
    open Matrix Module Binary Function Cap Saturation in
    open Relations Timed Signal Wiring in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
      (q : Fin n → C), path (road P q) → ∀ (i j : Fin (n+1)), i ≤ j →
      performs P (start P q) (fun _ _ a b ↦ sites b i = sites a j ∧
        ∀ t, t < i ∨ j ≤ t → sites b t = sites a t) := by
  intro n C S T _ P q path i j le
  obtain ⟨U, moves, _⟩ := makeKit P (start P q) (roadLinks P q path)
  obtain ⟨f, run, hit, off⟩ := Wiring.copies U i j
  rw [moves] at run
  apply weaken run
  intro x z a b spec
  have eq := spec.2 (show extras a = 0 from funext fun e ↦ Empty.elim e)
  rw [eq]
  refine ⟨congrArg (sites a) hit, ?_⟩
  intro t away
  apply congrArg (sites a)
  apply off
  rw [min_eq_left le, max_eq_right le]
  omega

end GroupOptimization.DeltaModularIP.Shared.Exchange

/-! # The contact bound on an induced line -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Exchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem triple :
    open Relations Border Timed Signal Wiring Console in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
      (q : Fin n → C), path (road P q) → ∀ (c : C) (i j k : Fin (n+1)), i < j → j < k →
      hit P c i → hit P c j → hit P c k → (∀ t, i < t → t < j → ¬hit P c t) →
      moves P (start P q) (exchanged i k i j i j) := tripleOf reread slide

theorem pair :
    open Relations Border Timed Signal Wiring Console in
    ∀ {n : ℕ} {C S T : Type} [Fintype T] (P : Board n Empty C S T)
      (q : Fin n → C), path (road P q) → ∀ (c : C) (l i j k : Fin (n+1)), l < i → i < j → j < k →
      hit P c i → hit P c k → (∀ t, l ≤ t → t ≤ j → t ≠ i → ¬hit P c t) →
      moves P (start P q) (exchanged l k i j l i) := pairOf reread slide

theorem finiteContact :
    open Relations Border Timed Signal Wiring Console GroupOptimization.DeltaModularIP.Shared.Alignment GroupOptimization.DeltaModularIP.Shared.Cross in
    ∀ {S T : Type} [Fintype S] [Fintype T], ∃ b : ℕ,
      ∀ {n : ℕ} {C : Type} (P : Board n Empty C S T) (q : Fin n → C),
        admissible P → path (road P q) → ∀ (c : C) (i j : Fin (n+1)),
        room b i j → hit P c i → hit P c j → j.val ≤ i.val+1 := finiteOf Console.noSwap triple pair

end GroupOptimization.DeltaModularIP.Shared.Exchange

namespace GroupOptimization.DeltaModularIP.Shared.Alignment

theorem contactBound : ContactBound := Exchange.contactBoundOf Exchange.finiteContact

end GroupOptimization.DeltaModularIP.Shared.Alignment

end
