import GeneralDeltaChallenges.AstraWalksChains
import GeneralDeltaIP.AstraWalks.Compatible

/-! # Reading a list of mutually linked tracks -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {L : Tracks} {S : Finset I} {m n i j k : ℕ} {r : Bool} {X Y : Finset ℕ}

def Precedes (r : Bool) (X Y : Finset ℕ) := ∀ i ∈ X, ∀ j ∈ Y, prior r i j

def weak (r : Bool) (i j : ℕ) := if r then j ≤ i else i ≤ j

theorem prior.weak (p : prior r i j) : Trails.weak r i j := by
  cases r <;> exact LT.lt.le p

theorem prior.trans (p : prior r i j) (q : prior r j k) : prior r i k := by
  cases r
  · exact lt_trans p q
  exact lt_trans q p

theorem Precedes.of_interval (a : Interval X) (b : Interval Y) (d : Disjoint X Y)
    (x : i ∈ X) (y : j ∈ Y) (h : prior r i j) : Precedes r X Y := by
  cases r
  · exact a.order b d x y h
  exact fun _ u _ v ↦ b.order a d.symm y x h _ v _ u

theorem Thread.arr (t : Thread) (i) : t.arrive i ∈ t.span i := (in_span ..).1
theorem Thread.dep (t : Thread) (i) : t.leave i ∈ t.span i := (in_span ..).2

namespace Tour

variable {T : Tour f S} {C : Series} {R : ℕ → Bool} {J : Type} {t : J → Thread}

def Reading (T : Tour f S) (C : Series) (m : ℕ) (R : ℕ → Bool) :=
  ∀ i, i+1 < m → T.Compatible (C i) (C (i+1)) (R i) (R (i+1))

theorem reading (o : T.Orderly L) (C : Series) (m : ℕ)
    (ok : ∀ i, i+1 < m → C i ∈ L ∧ C (i+1) ∈ L ∧ C i ≠ C (i+1)) :
    ∃ R, R 0 = false ∧ T.Reading C m R := by
  have ex (i : ℕ) (r : Bool) :
      ∃ s, i+1 < m → T.Compatible (C i) (C (i+1)) r s := by
    by_cases h : i+1 < m
    · obtain ⟨a,b,c⟩ := ok i h
      obtain ⟨s,t⟩ := o.align _ a _ b c r
      exact ⟨s,fun _ ↦ t⟩
    exact ⟨false,fun k ↦ (h k).elim⟩
  choose step u using ex
  let R (i : ℕ) := Nat.rec (motive := fun _ ↦ Bool) false step i
  exact ⟨R,rfl,fun i h ↦ u i (R i) h⟩

theorem Chain.span_inside {z : Thread} (h : T.Chain C m z)
    (a : Interval (C i)) (u : i < m) : z.span i ⊆ C i :=
  a.span (h.points _ u).1 (h.points _ u).2

theorem Parallel.start_inj (h : T.Parallel C m t) (u : 0 < m) :
    Function.Injective (fun j ↦ (t j).arrive 0) := by
  intro i j eq
  by_contra ne
  change (t i).arrive 0 = (t j).arrive 0 at eq
  exact disjoint_left.mp (h.sep _ u ne) ((t i).arr _) (eq.symm ▸ (t j).arr _)

theorem Parallel.order (h : T.Parallel C m t) (d : T.Reading C m R) (first : R 0 = false)
    {u v : J} (lt : (t u).arrive 0 < (t v).arrive 0) (hi : i < m) :
    Precedes (R i) ((t u).span i) ((t v).span i) := by
  have ne : u ≠ v := fun eq ↦ lt.ne (eq ▸ rfl)
  induction i with
  | zero =>
    exact Precedes.of_interval (interval_span _ _) (interval_span _ _) (h.sep _ hi ne)
      ((t u).arr _) ((t v).arr _) (by rw [first]; exact lt)
  | succ i ih =>
    have old := ih (by omega)
    have a := h.valid u
    have b := h.valid v
    have lt' := (d i hi).2 _ (a.points i (by omega)).2 _ (b.points i (by omega)).2
      _ (a.points _ hi).1 _ (b.points _ hi).1 (a.link _ hi) (b.link _ hi)
    exact Precedes.of_interval (interval_span _ _) (interval_span _ _) (h.sep _ hi ne)
      ((t u).arr _) ((t v).arr _) (lt'.mp (old _ ((t u).dep _) _ ((t v).dep _)))

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
