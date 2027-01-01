import GeneralDeltaChallenges.Paper3BlocksSearch

/-!
# Lemma 3.18. The first phase of the algorithm

The two matrix solves and all source-target searches are tabulated
before scanning for the first allowable augmentation. When no such
pair remains the same path tables determine the tags.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Test.Code

open scoped Classical

variable {I E K W J : Type}

open TableCluster

structure State (E : Type) where
  S : Set E
  T : Set E
  H : Set E

structure Assignment (E W : Type) where
  discard : Set W
  tag : E → Option W

def update (u : State E) (w : Chain E) (y : E) : State E :=
  ⟨insert (w.c 0) u.S, insert y u.T,
   (u.H \ Set.range (fun i : Fin (w.n+1) ↦ w.p i.val)) ∪
    Set.range (fun i : Fin w.n ↦ w.c (i.val+1))⟩

def route (s : W → Set E) (L D : Set W) (tab : W → E → Work (Option (Chain E)))
    (r : W × W × E) :=
  r.1 ∈ L ∧ r.1 ∉ D ∧ r.1 ≠ r.2.1 ∧ r.2.1 ∉ D ∧ r.2.2 ∈ s r.2.1 ∧
    (tab r.1 r.2.2).out.isSome

variable [Fintype W]

def classify (s : W → Set E) (L D : Set W) (tab : W → E → Work (Option (Chain E)))
    (e : E) : Option W :=
  first fun i ↦ {j | j ∈ L ∧ j ∉ D ∧ (e ∈ s j ∨ (tab j e).out.isSome)} = {i}

variable [Fintype E]

def decision (s : W → Set E) (L : Set W) (u : State E)
    (tab : W → E → Work (Option (Chain E))) : State E ⊕ Assignment E W :=
  let D := touched s u.S u.T
  let done := Sum.inr (⟨D,classify s L D tab⟩ : Assignment E W)
  match first (route s L D tab) with
  | none => done
  | some r =>
    match (tab r.1 r.2.2).out with
    | none => done
    | some w => Sum.inl (update u w r.2.2)

/-- Charged separately from the two basis solves and the searches:
scanning all candidate triples, updating the pivots and computing
the final discard and tag tables. -/
def scanCharge (e w : ℕ) := 64*(1+e+w)^3

variable [Fintype I] [Field K]

def attempt (M : Matrix I E K) (P : Set E) (s : W → Set E) (L : Set W) (u : State E) :
    Work (State E ⊕ Assignment E W) :=
  let a := gauss M (u.H ∪ u.S) (Fintype.card I)
  let b := gauss M (u.H ∪ u.T) (Fintype.card I)
  let tab i y := findPath P u.H (s i) a.out b.out y
  ⟨decision s L u tab,
    a.visits + b.visits + (∑ i, ∑ y, (tab i y).visits) +
      scanCharge (Fintype.card E) (Fintype.card W)⟩

def iterate (M : Matrix I E K) (P : Set E) (s : W → Set E) (L : Set W)
    (u : State E) : ℕ → Work (Assignment E W)
  | 0 => ⟨⟨Set.univ,fun _ ↦ none⟩,0⟩
  | fuel+1 =>
    let next := attempt M P s L u
    match next.out with
    | Sum.inr v => ⟨v,next.visits⟩
    | Sum.inl u' =>
      let v := iterate M P s L u' fuel
      ⟨v.out,next.visits + v.visits⟩

def process (M : Matrix I E K) (p : I → E) (P : Set E) (s : W → Set E) (L : Set W) :=
  iterate M P s L ⟨∅,∅,Set.range p⟩ (Fintype.card I + 1)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Test.Code
