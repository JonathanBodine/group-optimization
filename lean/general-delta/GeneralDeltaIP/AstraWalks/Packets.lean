import GeneralDeltaIP.AstraWalks.Chains
import GeneralDeltaIP.AstraWalks.Pivots

/-! # Packets of returns, and the separation of their middle strands -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}


def bandSize (m : ℕ) := 3*m+2

structure Packet (T : Tour f S) (C : Series) (m : ℕ) (X : Finset ℕ) where
  seq : Fin (bandSize m) → Thread
  returns : T.Returns C m seq
  sorted : StrictMono (fun j ↦ (seq j).arrive 0)
  inside : ∀ j, (seq j).arrive 0 ∈ X ∧ (seq j).arrive m ∈ X

def ClosedList (L : Tracks) (C : Series) (m : ℕ) :=
  2 ≤ m ∧ Distinct L C m ∧ C m = C 0

theorem ClosedList.mem (h : ClosedList L C m) (u : i ≤ m) : C i ∈ L := by
  rcases u.eq_or_lt with e|e
  · rw [e,h.2.2]
    exact h.2.1.1 _ (by have := h.1; omega)
  exact h.2.1.1 _ e

theorem ClosedList.inject (h : ClosedList L C m) (u : i < m) (v : j < m)
    (eq : C (i+1) = C (j+1)) : i = j := by
  have h₀ : 0 < m := Nat.zero_lt_of_lt u
  by_cases a : i+1 = m <;> by_cases b : j+1 = m
  · omega
  · rw [a,h.2.2] at eq
    have := h.2.1.2 h₀ (show j+1 < m from by omega) eq
    omega
  · rw [b,h.2.2] at eq
    have := h.2.1.2 (show i+1 < m from by omega) h₀ eq
    omega
  exact Nat.succ.inj (h.2.1.2 (show i+1 < m from by omega) (show j+1 < m from by omega) eq)

theorem ClosedList.read (h : ClosedList L C m) (o : T.Orderly L) :
    ∃ R, R 0 = false ∧ T.Reading C (m+1) R := by
  apply reading o
  intro i u
  have pos := h.1
  refine ⟨h.mem (by omega),h.mem (by omega),?_⟩
  by_cases last : i+1 = m
  · rw [last,h.2.2]
    exact fun eq ↦ (show i ≠ 0 from by omega) (h.2.1.2 (show i < m from by omega)
      (show 0 < m from by omega) eq)
  exact fun eq ↦ (Nat.ne_of_lt (Nat.lt_succ_self i)) (h.2.1.2
    (show i < m from by omega) (show i+1 < m from by omega) eq)

namespace Packet

abbrev Slot (m : ℕ) := Fin (bandSize m)

variable (P : Packet T C m X) (Q : Packet T C m Y)

theorem order (r : T.Reading C (m+1) R) (h₀ : R 0 = false)
    {u v : Slot m} (lt : u < v) (le : i ≤ m) :
    Precedes (R i) ((P.seq u).span i) ((P.seq v).span i) :=
  P.returns.1.order r h₀ (P.sorted lt) (Nat.lt_succ_of_le le)

def safe (i : ℕ) (u : Slot m) := i ≤ u.val ∧ u.val + i < bandSize m

theorem arrivals (r : T.Reading C (m+1) R) (h₀ : R 0 = false) (b : Before X Y)
    (le : i ≤ m) (u v : Slot m) (hu : safe i u) (hv : safe i v) :
    prior (R i) ((P.seq u).arrive i) ((Q.seq v).arrive i) := by
  induction i generalizing u v with
  | zero =>
    rw [h₀]
    exact b _ (P.inside _).1 _ (Q.inside _).1
  | succ i ih =>
    unfold safe at hu hv
    let a : Slot m := ⟨u.val+1,by omega⟩
    let d : Slot m := ⟨v.val-1,by omega⟩
    have ua : u < a := Nat.lt_succ_self _
    have dv : d < v := by change v.val-1 < v.val; omega
    have old := ih (by omega) a d
      (by unfold safe; dsimp [a]; omega) (by unfold safe; dsimp [d]; omega)
    have first := P.order r h₀ ua (show i ≤ m from by omega) _ ((P.seq u).dep _) _ ((P.seq a).arr _)
    have last := Q.order r h₀ dv (show i ≤ m from by omega) _ ((Q.seq d).arr _) _ ((Q.seq v).dep _)
    have p := P.returns.1.valid u
    have q := Q.returns.1.valid v
    have k : i+1 < m+1 := by omega
    exact ((r i k).2 _ (p.points i (by omega)).2 _ (q.points i (by omega)).2
      _ (p.points _ k).1 _ (q.points _ k).1 (p.link _ k) (q.link _ k)).mp
        ((first.trans old).trans last)

def lower (m : ℕ) : Slot m := ⟨m,by unfold bandSize; omega⟩
def upper (m : ℕ) : Slot m := ⟨2*m+1,by unfold bandSize; omega⟩
def rail (i : ℕ) := spanAt ((P.seq (lower m)).arrive i) ((P.seq (upper m)).arrive i)

include P Q in
theorem agree (r : T.Reading C (m+1) R) (h₀ : R 0 = false) (b : Before X Y) : R m = false := by
  have s : safe m (lower m) := by simp [safe,lower,bandSize]; omega
  have lt := P.arrivals Q r h₀ b le_rfl _ _ s s
  have lt' := b _ (P.inside (lower m)).2 _ (Q.inside (lower m)).2
  cases e : R m
  · rfl
  rw [e] at lt
  exact (lt'.not_ge (LT.lt.le lt)).elim

theorem rail_order (r : T.Reading C (m+1) R) (h₀ : R 0 = false) (le : i ≤ m) :
    prior (R i) ((P.seq (lower m)).arrive i) ((P.seq (upper m)).arrive i) :=
  P.order r h₀ (by simp [lower,upper]; omega : lower m < upper m) le
    _ ((P.seq _).arr _) _ ((P.seq _).arr _)

theorem separate (r : T.Reading C (m+1) R) (h₀ : R 0 = false) (b : Before X Y)
    (le : i ≤ m) : Disjoint (P.rail i) (Q.rail i) := by
  have a := P.rail_order r h₀ le
  have d := Q.rail_order r h₀ le
  have t := P.arrivals Q r h₀ b le (upper m) (lower m)
    (by simp [safe,upper,bandSize]; omega) (by simp [safe,lower,bandSize]; omega)
  refine disjoint_left.mpr fun j u v ↦ ?_
  simp only [rail,spanAt,mem_Icc] at u v
  cases e : R i <;> simp [prior,e] at a d t <;> omega

theorem middle (r : T.Reading C (m+1) R) (h₀ : R 0 = false) (le : i ≤ m)
    (u : Slot m) (lo : lower m < u) (hi : u < upper m) : (P.seq u).span i ⊆ P.rail i := by
  intro j v
  have l := P.order r h₀ lo le _ ((P.seq _).arr _) j v
  have h := P.order r h₀ hi le j v _ ((P.seq _).arr _)
  simp only [rail,spanAt,mem_Icc]
  cases e : R i <;> simp [prior,e] at l h <;> omega

end Packet
end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
