import GeneralDeltaChallenges.ConsoleAction

/-! # Exposing the site coordinates of a schedule -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Rows (n : ℕ) (E : Type) := Fin n ⊕ E

def sites (a : Bits (Rows n E)) : State n := a ∘ Sum.inl
def extras (a : Bits (Rows n E)) : Bits E := a ∘ Sum.inr

def performs [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (G : Rule R T) :=
  ∃ f, action P o f ∧ ∀ x z a, G x z a (f x z a)

def moves [Fintype E] [Fintype T] (P : Data (Rows n E) C S T) (o : Offset (Rows n E) T)
    (q : Test n) :=
  performs P o (fun _ _ a b ↦ extras b = extras a ∧ (extras a = 0 → q (sites a) (sites b)))

def allows [Fintype E] [Fintype T] (P : Data (Rows n E) C S T) (o : Offset (Rows n E) T)
    (q : Test n) :=
  ∃ G, both P o G true ∧ (∀ x z a b, G x z a b → extras b = extras a) ∧
    ∀ x z a b, extras a = 0 → extras b = 0 → (G x z a b ↔ q (sites a) (sites b))

def links [Fintype E] [Fintype T] (P : Data (Rows n E) C S T) (o : Offset (Rows n E) T) :=
  ∀ i j : Fin n, i.val + 1 = j.val → ∃ c,
    P.jump (.inl i) c = 1 ∧ P.jump (.inl j) c = 1 ∧
    ∀ x z a, extras a = 0 → (value P o x z a c = 0 ↔ sites a i = sites a j)

def Direct : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
    (o : Offset (Rows n E) T) (D : Set (Fin n)), D.ncard < n →
    allows P o (fun a b ↦ ∀ i ∈ D, a i = b i)

def Mirror : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
    (o : Offset (Rows n E) T) {q}, allows P o q → allows P o (fun a b ↦ q b a)

def Pull : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
    (o : Offset (Rows n E) T) {f q r}, moves P o f → allows P o q →
    (∀ a b c, f a b → (q b c ↔ r a c)) → allows P o r

def Guard : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
    (o : Offset (Rows n E) T), links P o → ∀ {q}, allows P o q →
    ∀ i j : Fin n, i.val+1 = j.val → allows P o (fun a b ↦ a i = a j ∧ q a b)

def MakeKit : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
    (o : Offset (Rows n E) T), links P o → ∃ U : Kit n, U.moves = moves P o ∧ U.allows = allows P o

end GroupOptimization.GeneralDeltaIP.Console
