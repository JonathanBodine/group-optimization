import GeneralDeltaChallenges.AstraWalksLinkage

/-! # The computable cutwidth bound -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


def Width (f : I → Dart V) (S : Finset I) (r : V → ℕ) (w : ℕ) :=
  Function.Injective r ∧ ∀ t, (S.filter (fun i ↦ crosses r t (f i))).card ≤ w

/-- Primitive-recursive bounds. Taking the monotone closure also covers empty track lists. -/
def upTo (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => b 0
  | n+1 => max (b (n+1)) (upTo b n)

namespace Tour

def tracksBound (a q : ℕ) := upTo (fun k ↦ bound a k (listSize a - 2)) (initialBound a q)

def componentWidth (a q : ℕ) :=
  let k := tracksBound a q
  let h := upTo (pathBound (returnLimit a)) k
  k + 4*a * (k*(2*h+1))

end Tour

def omegaBound (a q b : ℕ) := Tour.componentWidth (max 1 (a+b)) (q+b)

def Cutwidth : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (a q b : ℕ),
    FewWords f a → FewCycles f q → (∑ v, (imbalance f v).natAbs) ≤ b →
    ∃ r, Width f univ r (omegaBound a q b)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
