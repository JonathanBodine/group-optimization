import GeneralDeltaChallenges.Paper2TUMinor

/-! # Lemma 2.10, bounded-order pivot closure and TU recognition

An arbitrary labelling of the basis columns in [I | D] is allowed. The
two exchange lists start independently at the original basis. We enumerate
ordered pivot choices, so no nonsingularity oracle is used. Invalid choices
stop on the first zero pivot. Every nonzero test and each scalar field
operation is charged, including both complete support tables. Forming the
digraphs from these tables and answering the reachability queries require
only Boolean and index operations.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

namespace PivotSearch

variable {r n : ℕ} {K : Type}

/-- A dense standard representation with basis columns named in row order. -/
structure Chart (K : Type) (r n : ℕ) where
  table : Matrix (Fin r) (Fin n) K
  base : Fin r → Fin n

abbrev Family (n : ℕ) := Finset (Finset (Fin n))
abbrev Pivot (r n : ℕ) := Fin r × Fin n
abbrev Plan (r n : ℕ) := List (Bool × Pivot r n)

/-- Below, a plan uses true for the first tableau and false for the second. -/
def side (p : Plan r n) (d : Bool) : List (Pivot r n) :=
  (p.filter (fun a ↦ a.1 == d)).map Prod.snd

def letters (r n : ℕ) : Plan r n :=
  [true,false].product ((List.finRange r).product (List.finRange n))

def plans (r n : ℕ) : ℕ → List (Plan r n)
  | 0 => [[]]
  | t+1 => [] :: (letters r n).flatMap fun a ↦ (plans r n t).map (a :: ·)

/-- Field operation counts. Value retrieval, branch control, indices and
Boolean work do not incur field operations. -/
structure Counted (α : Type) where
  val : α
  work : ℕ

namespace Counted

def read (x : K) : Counted K := ⟨x,0⟩

def sub [Sub K] (u v : Counted K) : Counted K := ⟨u.val - v.val,u.work+v.work+1⟩
def mul [Mul K] (u v : Counted K) : Counted K := ⟨u.val * v.val,u.work+v.work+1⟩
def div [Div K] (u v : Counted K) : Counted K := ⟨u.val / v.val,u.work+v.work+1⟩
def nz [Zero K] [DecidableEq K] (x : K) : Counted Bool := ⟨decide (x ≠ 0),1⟩

def dense {α : Type} (f : Fin r → Fin n → Counted α) :
    Counted (Matrix (Fin r) (Fin n) α) :=
  ⟨Matrix.of fun i j ↦ (f i j).val,∑ i, ∑ j, (f i j).work⟩

end Counted

/-- Each directed graph records also the extra anchors from its own
exchange lists. The user-supplied anchors are added at query time. -/
structure Query (n : ℕ) where
  arc : Fin n → Fin n → Bool
  sources : Finset (Fin n)
  targets : Finset (Fin n)

def Query.reached (Q : Query n) (A : Set (Fin n)) : Set (Fin n) :=
  {v | ∃ u ∈ A ∪ (Q.sources : Set (Fin n)), Relation.ReflTransGen
    (fun x y ↦ Q.arc x y = true) u v}

def Query.accepts (Q : Query n) (A B : Set (Fin n)) : Prop :=
  Disjoint (Q.reached A) (B ∪ (Q.targets : Set (Fin n)))

def network (S : Family n) (p : Plan r n) (b u v : Fin r → Fin n)
    (L R : Matrix (Fin r) (Fin n) Bool) : Query n where
  arc i j := decide ((∃ k, u k = i ∧ L k j = true) ∨ (∃ k, v k = j ∧ R k i = true) ∨
    ∃ T ∈ S, i ∈ T ∧ j ∈ T)
  sources := (p.map fun a ↦ if a.1 then b a.2.1 else a.2.2).toFinset
  targets := (p.map fun a ↦ if a.1 then a.2.2 else b a.2.1).toFinset

variable [Field K]

def Standard (P : Chart K r n) : Prop :=
  ∀ i j, P.table i (P.base j) = if i = j then 1 else 0

/-- A successful update renames exactly one basis column. -/
def update (P : Chart K r n) (a : Pivot r n) : Counted (Chart K r n) :=
  let x := fun i j ↦ Counted.read (P.table i j)
  let tab := Counted.dense fun i j ↦
    let top := (x a.1 j).div (x a.1 a.2)
    if i = a.1 then top else (x i j).sub ((x i a.2).mul top)
  ⟨⟨tab.val,Function.update P.base a.1 a.2⟩,tab.work⟩

variable [DecidableEq K]

def run (P : Chart K r n) : List (Pivot r n) → Counted (Option (Chart K r n))
  | [] => ⟨some P,0⟩
  | a :: p =>
    let test := Counted.nz (P.table a.1 a.2)
    if test.val then
      let U := update P a
      let rest := run U.val p
      ⟨rest.val,test.work+U.work+rest.work⟩
    else ⟨none,test.work⟩

def support (P : Chart K r n) := Counted.dense fun i j ↦ Counted.nz (P.table i j)

def trial (P : Chart K r n) (S : Family n) (p : Plan r n) : Counted (Option (Query n)) :=
  let L := run P (side p true)
  let R := run P (side p false)
  match L.val, R.val with
  | some U, some V =>
    let u := support U
    let v := support V
    ⟨some (network S p P.base U.base V.base u.val v.val),L.work+R.work+u.work+v.work⟩
  | _, _ => ⟨none,L.work+R.work⟩

def reduce (P : Chart K r n) (S : Family n) (t : ℕ) : Counted (List (Query n)) :=
  let jobs := (plans r n t).map (trial P S)
  ⟨jobs.filterMap Counted.val,(jobs.map Counted.work).sum⟩

open scoped Classical in
noncomputable def shoreRank (P : Chart K r n) (X : Set (Fin n)) :=
  (P.table.submatrix id (Subtype.val : ↥X → Fin n)).rank

def Feasible (P : Chart K r n) (S : Family n) (t : ℕ) (A B X : Set (Fin n)) : Prop :=
  A ⊆ X ∧ B ⊆ Xᶜ ∧
  (∀ T ∈ S, (T : Set (Fin n)) ⊆ X ∨ (T : Set (Fin n)) ⊆ Xᶜ) ∧
  shoreRank P X + shoreRank P Xᶜ - P.table.rank ≤ t

def TULift (P : Chart K r n) : Prop :=
  ∃ D : Matrix (Fin r) (Fin n) ℤ, D.IsTotallyUnimodular ∧ P.table = D.map (Int.castRingHom K)

/-- Part (1) for all fields including the binary field and the rationals.
Arbitrary finite groups of inseparable labels may replace disjoint
triangles. The second equivalence includes the convention of requiring
both shores to be nonempty, reusing the very same support tables.
The TU conclusion applies to every successful prefix. -/
def PivotClosure : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] {r n : ℕ} (P : Chart K r n),
    Standard P → ∀ (S : Family n) (t : ℕ),
      let jobs := reduce P S t
      P.table.rank = r ∧
      jobs.val.length ≤ (1 + 2*r*n)^t ∧
      jobs.work ≤ (1 + 2*r*n)^t * ((1 + 3*r*n)*t + 2*r*n) ∧
      (1 ≤ n → jobs.work ≤ 3^t * (4*t + 2) * n^(2*t + 4)) ∧
      (∀ A B : Set (Fin n),
        ((∃ X, Feasible P S t A B X) ↔ (∃ Q ∈ jobs.val, Q.accepts A B)) ∧
        ((∃ X, Feasible P S t A B X ∧ X.Nonempty ∧ Xᶜ.Nonempty) ↔
          (∃ Q ∈ jobs.val, ∃ x y : Fin n, Q.accepts (insert x A) (insert y B)))) ∧
      (TULift P → ∀ (p : List (Pivot r n)) U, (run P p).val = some U → TULift U)

end PivotSearch

def PivotClosureAndTU : Prop := PivotSearch.PivotClosure ∧ TUWithMinor

end GroupOptimization.GeneralDeltaIP.Paper.S2
