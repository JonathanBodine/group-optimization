import GeneralDeltaChallenges.SlotUniform
import GeneralDeltaChallenges.SlotLinks

/-! # Bounded advice for a repeated pattern -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

abbrev Pair (k : ℕ) := Fin k × Fin k

structure Contacts (k m : ℕ) where
  meet : Finset (Pair k)
  a : Pair k → Fin m
  b : Pair k → Fin m

def Contacts.ker (p : Contacts k m) (g : Fin m → Fin k) (z : Fin m → Bits r)
    (j l : Fin m) :=
  let e := (g j,g l)
  e ∈ p.meet ∧ z j - z (p.a e) = z l - z (p.b e)

def Trace : Prop :=
  ∀ {r m k : ℕ} {g : Fin m → Fin k} {y z : Fin m → Bits r},
    0 < m → agrees g z y → ∃ p : Contacts k m, p.ker g z = ker y

structure Hint (s k m : ℕ) where
  ref : Fin s
  side : Bool
  pairs : Contacts k m
  guess : Fin m
  fixed : Bool

structure Advice (s k m : ℕ) where
  lone : Fin s
  ties : Links k m
  o : Fin m
  base : Fin k → Fin m
  hint : Fin k → Hint s k m

abbrev Guide (s k m : ℕ) := Finset (Fin k) → Advice s k m

def rel (g : Fin m → Fin k) (z : Fin m → Bits r) (a : Fin k → Fin m) (j : Fin m) :=
  z j - z (a (g j))

def Hint.read (p : Hint s k m) (g : Fin m → Fin k) (T : Task s r n m)
    (B : Finset (Fin m)) (R : Fin m → Fin m → Prop) :=
  if p.fixed then p.guess else copies B R (p.pairs.ker g (T p.ref p.side).z) p.guess

def Advice.origin (p : Advice s k m) (g : Fin m → Fin k) (T : Task s r n m)
    (A : Finset (Fin k)) (z : Fin m → Bits r) (j : Fin m) :=
  if g j ∈ A then j else
    (p.hint (g j)).read g T (carrier g A) (ker (rel g z p.base))

structure Schema (r k m : ℕ) where
  group : Fin m → Fin k
  w : Fin m → Bits r

def Advice.chart (p : Advice s k m) (g : Fin m → Fin k) (T : Task s r n m)
    (A : Finset (Fin k)) (i : Fin s) (z : Fin m → Bits r) : Schema r k m :=
  if A = ∅ then ⟨fun _ ↦ g p.o,0⟩
  else if i = p.lone then ⟨p.ties.cls ∘ g,p.ties.relative g z⟩
  else ⟨fun _ ↦ g p.o,rel g z p.base ∘ p.origin g T A z⟩

def design (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m)
    (i : Fin s) (a : Bool) :=
  let z := (T i a).z
  let A := active g z
  (G A).chart g T A i z

def Schema.apply (p : Schema r k m) (v : Fin k → Bits r) (j : Fin m) :=
  v (p.group j) + p.w j

def Schema.ready (p : Schema r k m) (t : Trial r n m) :=
  PathBundle.valid t.U (Matrix.of p.w)ᵀ p.group

def Schema.good (p : Schema r k m) (g : Fin m → Fin k) (t : Trial r n m) (y : Fin m → Bits r) :=
  p.ready t ∧ ∀ v, merges y (p.apply v) ∧ agrees g t.z (p.apply v)

def AdviceExists : Prop :=
  ∀ {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m},
    0 < s → 0 < m → possible g T →
    ∃ G : Guide s k m, ∃ b x, accepts g T b x ∧
      ∀ i, (design g T G i (b i)).good g (T i (b i)) (x i)

end GroupOptimization.GeneralDeltaIP.PathSlots
