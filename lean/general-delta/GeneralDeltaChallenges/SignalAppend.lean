import GeneralDeltaChallenges.SignalSchedule

/-! # Sequential composition of schedules -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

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

def OffsetTimes : Prop :=
  ∀ {R C I J E V : Type} [Fintype I] [Fintype J] [Fintype E] [Fintype V]
    (M : Schedule R C I J) (N : Schedule R C E V), ∃ l, precedes M N l

def Append : Prop :=
  ∀ {R C S T I J E V : Type} [Fintype I] [Fintype E] [Fintype R] [Fintype T]
    (P : Data R C S T) (o : Offset R T) (M : Schedule R C I J) (N : Schedule R C E V)
    (l : ℤ), precedes M N l → ∀ x z a b w,
    runs P o (append M N l) x z a b w ↔ ∃ c,
      runs P o M x z a c (w ∘ Sum.inl) ∧ runs P o N x z c b (w ∘ Sum.inr)

def Compose : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (F G : Rule R T) (r s : Bool), realizes P o F r → realizes P o G s →
    uniqueMid F G → realizes P o (composite F G) (r || s)

def Rewrite : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (F G : Rule R T) (r s : Bool), realizes P o F r → (s = true → r = true) →
    (∀ x z a b, F x z a b ↔ G x z a b) → realizes P o G s

end GroupOptimization.GeneralDeltaIP.Signal
