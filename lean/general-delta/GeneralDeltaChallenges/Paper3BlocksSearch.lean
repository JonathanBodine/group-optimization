import GeneralDeltaChallenges.Paper3Blocks

/-!
# Lemma 3.18. Elementary finite-table search routines

All enumerations are fixed independently of the matrix. A table is
evaluated once on its finite domain and subsequent reads are lookups.
The loops carry upper charges for scalar operations, comparisons and
table accesses. `first` scans in index order. Even a quadratic scan
of candidates is allowed for `best`. Paths need only the finite prefix
through index `n+1`.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Test.Code

open scoped Classical

variable {I E K W J : Type}

structure Work (α : Type) where
  out : α
  visits : ℕ

def first {A : Type} [Fintype A] (P : A → Prop) : Option A :=
  letI := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  let T := Finset.univ.filter P
  if h : T.Nonempty then some (T.min' h) else none

def best {A : Type} [Fintype A] (P : A → Prop) (score : A → ℕ) : Option A :=
  first fun i ↦ P i ∧ ∀ j, P j → score i ≤ score j

section Basis

variable [Field K] [Fintype I] [Fintype E]

def sweep (M : Matrix I E K) (i : I) (x : E) :=
  M - Matrix.vecMulVec (M.col x) (fun e ↦ M i e / M i x)

/-- Substitute the solved coefficients into the pivot row. -/
def back (M : Matrix I E K) (i : I) (x : E) (X : Set E)
    (b : E → E → K) (r e : E) :=
  if r = x then (M i e - ∑ z ∈ X.toFinset.erase x, b z e * M i z) / M i x
  else b r e

/-- Scan at most `|I||E|` pivots. A rank-one sweep and substitution
visit at most a constant times `|I||E| + |E|²` scalar entries. -/
def gauss (M : Matrix I E K) (X : Set E) : ℕ → Work (E → E → K)
  | 0 => ⟨0,(Fintype.card E + 1)^2⟩
  | fuel+1 =>
    let charge := 32*(1 + Fintype.card I + Fintype.card E)^2
    match first (fun r : I × E ↦ r.2 ∈ X ∧ M r.1 r.2 ≠ 0) with
    | none => ⟨0,charge⟩
    | some (i,x) =>
      let b := gauss (sweep M i x) (X \ {x}) fuel
      ⟨back M i x X b.out,charge + b.visits⟩

end Basis

structure Chain (E : Type) where
  n : ℕ
  p : ℕ → E
  c : ℕ → E

def Chain.start (x u : E) : Chain E := ⟨0,fun _ ↦ x,fun _ ↦ u⟩

def Chain.extend (v : Chain E) (x u : E) : Chain E :=
  ⟨v.n+1,fun i ↦ if i ≤ v.n then v.p i else x,
    fun i ↦ if i ≤ v.n then v.c i else u⟩

def Chain.finish (v : Chain E) (y : E) : Chain E :=
  ⟨v.n,v.p,fun i ↦ if i ≤ v.n then v.c i else y⟩

section Paths

variable [Field K] [Fintype E] (P H X : Set E) (a b : E → E → K)

def seed (x : E) : Option (Chain E) :=
  (first fun u ↦ x ∈ H ∧ u ∈ X ∧ a x u ≠ 0).map (Chain.start x)

def follows (v : E → Option (Chain E)) (x : E) (z : E × E) : Prop :=
  x ∈ H ∧ (v z.1).isSome ∧ z.2 ∈ P ∧ b z.1 z.2 ≠ 0 ∧ a x z.2 ≠ 0

def grow (v : E → Option (Chain E)) (x : E) : Option (Chain E) :=
  match v x with
  | some w => some w
  | none =>
    match first (follows P H a b v x) with
    | none => none
    | some (r,u) => (v r).map (fun w ↦ w.extend x u)

/-- Breadth-first layers on the common pivots, scanning all pairs
of a predecessor pivot and a physical column. -/
def levels : ℕ → Work (E → Option (Chain E))
  | 0 => ⟨seed H X a,16*(Fintype.card E+1)^2⟩
  | r+1 =>
    let prev := levels r
    ⟨grow P H a b prev.out,prev.visits + 32*(Fintype.card E+1)^3⟩

def lastAt (b : E → E → K) (v : E → Option (Chain E)) (y x : E) :=
  (v x).isSome ∧ b x y ≠ 0

def lengthAt (v : E → Option (Chain E)) (x : E) := ((v x).map Chain.n).getD 0

def findPath (y : E) : Work (Option (Chain E)) :=
  let tab := levels P H X a b (Fintype.card E)
  let result := (best (lastAt b tab.out y) (lengthAt tab.out)).bind
    fun x ↦ (tab.out x).map (fun w ↦ w.finish y)
  ⟨result, tab.visits + 32*(Fintype.card E+1)^2⟩

end Paths

end GroupOptimization.GeneralDeltaIP.Paper.S3.Test.Code
