import GeneralDeltaChallenges.AstraWalksOrderly

/-! # Parallel chains and returns on tracks -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


abbrev Series := ℕ → Finset ℕ

structure Thread where
  arrive : ℕ → ℕ
  leave : ℕ → ℕ

def Thread.span (t : Thread) (i : ℕ) := spanAt (t.arrive i) (t.leave i)

def Distinct (L : Tracks) (C : Series) (m : ℕ) :=
  (∀ i < m, C i ∈ L) ∧ Set.InjOn C (Set.Iio m)

namespace Tour

variable {S : Finset I} (T : Tour f S)

structure Chain (C : Series) (m : ℕ) (t : Thread) : Prop where
  points : ∀ i < m, t.arrive i ∈ C i ∧ t.leave i ∈ C i
  link : ∀ i, i+1 < m → T.Contact (t.leave i) (t.arrive (i+1))
  first : t.arrive 0 = t.leave 0
  last : t.arrive (m-1) = t.leave (m-1)

structure Parallel {J : Type} (C : Series) (m : ℕ) (t : J → Thread) : Prop where
  valid : ∀ j, T.Chain C m (t j)
  sep : ∀ i < m, Pairwise fun j k ↦ Disjoint ((t j).span i) ((t k).span i)

def listSize (a : ℕ) := 2*a+1
def chainLimit (a : ℕ) := (listSize a).choose 2+2

def ParallelChains : Prop :=
  ∀ {V I : Type} {f : I → Dart V} {S : Finset I} (T : Tour f S) (a : ℕ) (L : Tracks),
    FewWords f a → T.Orderly L → ∀ (C : Series), Distinct L C (listSize a) →
    ∀ {J : Type} [Fintype J] (t : J → Thread), T.Parallel C (listSize a) t →
    Fintype.card J < chainLimit a

def Across {J : Type} (t : J → Thread) (m : ℕ) :=
  ∃ z : ℕ, (∀ j, (t j).leave 0 < z ∧ z ≤ (t j).arrive m) ∨
           (∀ j, (t j).arrive m < z ∧ z ≤ (t j).leave 0)

def Returns {J : Type} (C : Series) (m : ℕ) (t : J → Thread) :=
  T.Parallel C (m+1) t ∧ Across t m

def returnLimit (a : ℕ) := chainLimit a + 3*listSize a + 2

def FewReturns (L : Tracks) (b : ℕ) := ∀ m ≥ 2, ∀ (C : Series), Distinct L C m → C m = C 0 →
  ∀ {J : Type} [Fintype J] (t : J → Thread), T.Returns C m t → Fintype.card J < b

def bound (a k : ℕ) : ℕ → ℕ
  | 0 => k
  | j+1 => let w := bound a k j; w + 2*a*w^(j+2)

def ParallelReturns : Prop :=
  ∀ {V I : Type} {f : I → Dart V} {S : Finset I} (T : Tour f S) (a : ℕ) (L : Tracks),
    FewWords f a → T.Orderly L →
    ∃ M, Refines M L ∧ T.Orderly M ∧ M.card ≤ bound a L.card (listSize a-2) ∧
      T.FewReturns M (returnLimit a)

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
