module

public import Challenges.DeltaModularIP.Shared.Charts

/-! # Compatible cells and boundary tests (Appendices D.18 and D.21) -/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.BinaryCharts

open Function Matrix Module
open scoped Classical

variable {R C : Type}

/-- Lemma 9.3, Step 2(a). No pair of rows in F realizes all four pairs of bits on Y. -/
def Compatible (M : Matrix R C (ZMod 2)) (F : Set R) (Y : Set C) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, ¬ ∀ a b, ∃ x ∈ Y, M f x = a ∧ M g x = b

/-- Lemma 9.3, Step 2(a). A row is active where it takes both values. -/
def Active (M : Matrix R C (ZMod 2)) (f : R) (P : Set C) : Prop :=
  ¬ ∀ x ∈ P, ∀ y ∈ P, M f x = M f y

/-- Lemma 9.3, Step 2(a). Each row may be complemented independently on each part. -/
def Flips (M N : Matrix R C (ZMod 2)) (F : Set R) (parts : Set (Set C))
    (u : R → Set C → ZMod 2) : Prop :=
  ∀ f ∈ F, ∀ P ∈ parts, ∀ x ∈ P, N f x = M f x + u f P

/-- Lemma 9.3, Step 2(a). Test the flipped rows on Y, usually the union of the parts.
In Step 2(b) the test is also applied just to the sample. -/
def AdmitsFlips (M : Matrix R C (ZMod 2)) (F : Set R) (parts : Set (Set C)) (Y : Set C) : Prop :=
  ∃ N u, Flips M N F parts u ∧ Compatible N F Y

/-- Lemma 9.3, Step 2. The cells indexed by false and true are X₁ and X₂.
The state records the rows and columns removed in the first `steps` refinements. -/
structure CellMerge (R C : Type) where
  M : Matrix R C (ZMod 2)
  cell : Bool → Set C
  nonempty : ∀ b, (cell b).Nonempty
  disjoint : Disjoint (cell false) (cell true)
  compatible : ∀ b, Compatible M Set.univ (cell b)
  rows : Set R
  cols : Set C
  steps : ℕ

namespace CellMerge

variable (s : CellMerge R C)

/-- Lemma 9.3, Step 2(a). X includes the columns that will be removed during refinement. -/
def X := s.cell false ∪ s.cell true

/-- Lemma 9.3, Step 2(a). Each step refines by exactly the rows it removes. The parts are
therefore the nonempty classes of the removed rows' values within each surviving cell. -/
def parts : Set (Set C) :=
  {P | ∃ b, ∃ x ∈ s.cell b \ s.cols,
    P = {y ∈ s.cell b \ s.cols | ∀ f ∈ s.rows, s.M f y = s.M f x}}

/-- Lemma 9.3, Step 2(b). A pattern records the entries of a column on the specified rows. -/
def pattern (F : Set R) (x : C) : F → ZMod 2 := fun f ↦ s.M f.val x

/-- Lemma 9.3, Step 2(b). A family eligible for the next refinement. -/
def Obstruction (Q : Set R) : Prop :=
  Q ⊆ s.rowsᶜ ∧ Q.ncard ≤ 4 ∧ ¬ AdmitsFlips s.M Q s.parts (⋃₀ s.parts)

/-- Lemma 9.3, Step 2(b). Take one representative of every pattern in each active part and
no columns in the other parts. -/
def Sample (Q : Set R) (S : Set C) : Prop :=
  S ⊆ ⋃₀ s.parts ∧ ∀ P ∈ s.parts,
    if ∃ f ∈ Q, Active s.M f P then
      Set.BijOn (s.pattern Q) (S ∩ P) (s.pattern Q '' P)
    else Disjoint S P

/-- Lemma 9.3, Step 2(b). Remove Q and S. The new parts split the old parts by the values on Q. -/
def Step (t : CellMerge R C) : Prop :=
  ∃ Q S, s.Obstruction Q ∧ s.Sample Q S ∧
    t = {s with rows := s.rows ∪ Q, cols := s.cols ∪ S, steps := s.steps + 1}

/-- Lemma 9.3, Step 2(b). Start with the two cells and no removals. -/
def Reachable : Prop :=
  Relation.ReflTransGen Step {s with rows := ∅, cols := ∅, steps := 0} s

/-- Lemma 9.3, Step 2(b). At termination every family of at most four remaining rows
admits compatible flips. -/
def Finished : Prop :=
  s.Reachable ∧ ∀ Q ⊆ s.rowsᶜ, Q.ncard ≤ 4 → AdmitsFlips s.M Q s.parts (⋃₀ s.parts)

/-- Lemma 9.3, Step 2(c). Use unordered pairs so that a link has just one group and one array. -/
def pairs : Set (Set (Set C)) :=
  {L | ∃ P ∈ s.parts, ∃ P' ∈ s.parts, P ⊆ s.cell false ∧ P' ⊆ s.cell true ∧ L = {P, P'}}

/-- Lemma 9.3, Step 2(c). On a linked pair L these common active rows form its group. -/
def group (L : Set (Set C)) : Set R := {f ∈ s.rowsᶜ | ∀ P ∈ L, Active s.M f P}

/-- Lemma 9.3, Step 2(c). On an active part two rows have the same split exactly when they
agree up to complementation. -/
def SameSplit (P : Set C) (f g : R) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, s.M f x - s.M g x = s.M f y - s.M g y

/-- Lemma 9.3, Step 2(c). The two splits must differ on each of the parts. -/
def Separated (L : Set (Set C)) (f g : R) : Prop := ∀ P ∈ L, ¬ s.SameSplit P f g

/-- Lemma 9.3, Step 2(c). Three common active rows with pairwise distinct splits on both parts. -/
def links : Set (Set (Set C)) :=
  {L ∈ s.pairs | ∃ u : Fin 3 → R, (∀ i, u i ∈ s.group L) ∧
    Pairwise fun i j ↦ s.Separated L (u i) (u j)}

/-- Lemma 9.3, Step 2(c). On each unlinked pair, U lists mutually separated rows. Every common
active row shares a listed split on its chosen erased part, which gives maximality. -/
def Erasures (U : Set (Set C) → Set R) (erase : R → Set C) : Prop :=
  ∀ L ∈ s.pairs \ s.links, U L ⊆ s.group L ∧ (U L).ncard ≤ 2 ∧
    (U L).Pairwise (s.Separated L) ∧
    ∀ f ∈ s.group L, erase f ∈ L ∧ ∃ g ∈ U L, s.SameSplit (erase f) f g

/-- Lemma 9.3, Step 2(c). A private row is active only here, or is erased on its other active
part in an unlinked pair. Inactive rows are private nowhere. -/
def PrivateAt (erase : R → Set C) (f : R) (P : Set C) : Prop :=
  f ∈ s.rowsᶜ ∧ P ∈ s.parts ∧ Active s.M f P ∧
    ∀ Q ∈ s.parts, Q ≠ P → Active s.M f Q → {P, Q} ∉ s.links ∧ erase f = Q

/-- Lemma 9.3, Step 2(e). The groups at P are indexed by the links incident with P. -/
def incident (P : Set C) := {L ∈ s.links | P ∈ L}

/-- Lemma 9.3, Step 2(e). Compare the two patterns independently. -/
def DistinctPatterns (L K : Set (Set C)) (x y : C) : Prop :=
  s.pattern (s.group L) x ≠ s.pattern (s.group L) y ∧
  s.pattern (s.group K) x ≠ s.pattern (s.group K) y

/-- Lemma 9.3, Step 2(e). One list of special columns per part and unordered pair of groups. -/
abbrev Lists (C : Type) := Set C → Set (Set C) → Set (Set C) → Set C

/-- Lemma 9.3, Step 2(e). The last condition expresses maximality of each list. -/
def MaximalLists (T : Lists C) : Prop :=
  ∀ P ∈ s.parts, ∀ L ∈ s.incident P, ∀ K ∈ s.incident P, L ≠ K →
    T P L K = T P K L ∧ T P L K ⊆ P ∧ (T P L K).Pairwise (s.DistinctPatterns L K) ∧
    ∀ x ∈ P, ∃ y ∈ T P L K, ¬ s.DistinctPatterns L K x y

/-- Lemma 9.3, Step 2(e). A pattern is special on L if selected with any other group at P. -/
def special (T : Lists C) (P : Set C) (L : Set (Set C)) : Set (s.group L → ZMod 2) :=
  ⋃ K ∈ s.incident P \ {L}, s.pattern (s.group L) '' T P L K

/-- Lemma 9.3, Step 2(e). Singletons index the free zones, links the nonspecial zones. -/
def arrays := s.links ∪ (fun P ↦ {P}) '' s.parts

/-- Lemma 9.3, Step 2(e). The free zone consists of columns special on every incident group. -/
def zone (T : Lists C) (P : Set C) (L : Set (Set C)) : Set C :=
  if L = {P} then {x ∈ P | ∀ K ∈ s.incident P, s.pattern (s.group K) x ∈ s.special T P K}
  else {x ∈ P | s.pattern (s.group L) x ∉ s.special T P L}

/-- Lemma 9.3, Step 2(g). An array has one free zone or the two zones of a link. -/
def arrayCols (T : Lists C) (L : Set (Set C)) := ⋃ P ∈ L, s.zone T P L

/-- Lemma 9.3, Step 2(g). Add the private rows varying in their own part's zone to the group
of a link. A free zone has only private rows. -/
def arrayRows (erase : R → Set C) (T : Lists C) (L : Set (Set C)) : Set R :=
  {f | (L ∈ s.links ∧ f ∈ s.group L) ∨
    ∃ P ∈ L, s.PrivateAt erase f P ∧ Active s.M f (s.zone T P L)}

/-- Lemma 9.3, Step 2(g). Exactly the entries retained inside X. -/
def InArray (erase : R → Set C) (T : Lists C) (f : R) (x : C) : Prop :=
  ∃ L ∈ s.arrays, f ∈ s.arrayRows erase T L ∧ x ∈ s.arrayCols T L

/-- Lemma 9.3, Step 2(g). M' is zero off the arrays within X. -/
def trimmed (erase : R → Set C) (T : Lists C) : Matrix R C (ZMod 2) :=
  Matrix.of fun f x ↦ if x ∉ s.X ∨ s.InArray erase T f x then s.M f x else 0

/-- Lemma 9.3, Step 2(g). On each array apply compatible part flips, then complement the rows
that read one at the chosen column. The other entries of M' stay fixed. -/
def Normalized (erase : R → Set C) (T : Lists C) (M'' : Matrix R C (ZMod 2)) : Prop :=
  (∀ f x, ¬ s.InArray erase T f x → M'' f x = s.trimmed erase T f x) ∧
  ∀ L ∈ s.arrays,
    let F := s.arrayRows erase T L
    let Y := s.arrayCols T L
    ∃ N u, Flips s.M N F L u ∧ Compatible N F Y ∧
      (Y.Nonempty → ∃ x ∈ Y, ∀ f ∈ F, ∀ y ∈ Y, M'' f y = N f y + N f x)

end CellMerge

/-! ### Appendix D.21. Boundary tests -/

/-- Lemma D.46(1). Coordinates are the marks b,a, the four cycle edges in order
and the four attachments. A linear form takes arbitrary values m on the mark units
and x on the independent vertex units. -/
abbrev CycleLabels := Fin 2 ⊕ Fin 4 ⊕ Fin 4

/-- Lemma D.46(1). The cycle readings with attachment offsets a+b, a, b, 0. -/
def cycleReadings (w : (Fin 2 → ZMod 2) × (Fin 4 → ZMod 2)) : CycleLabels → ZMod 2 :=
  let m := w.1
  let x := w.2
  Sum.elim m (Sum.elim
    ![x 0 + x 1, x 1 + x 2, x 2 + x 3, x 3 + x 0]
    ![x 0 + m 0 + m 1, x 1 + m 1, x 2 + m 0, x 3])

/-- Lemma D.46(2). Coordinates are the marks a,b,c, the rail edges, the rungs and
the attachments. The rails t and s are indexed by false and true respectively. -/
abbrev LadderLabels := Fin 3 ⊕ (Bool × Fin 2) ⊕ Fin 3 ⊕ (Bool × Fin 3)

/-- Lemma D.46(2). Evaluate a linear form with mark values m and vertex values x. -/
def ladderReadings (p : Equiv.Perm (Fin 3))
    (w : (Fin 3 → ZMod 2) × (Bool × Fin 3 → ZMod 2)) : LadderLabels → ZMod 2 :=
  let m := w.1
  let x := w.2
  let top := ![m 0, m 1, m 0 + m 1]  -- p permutes the top offsets a, b, a+b.
  let bottom := ![m 2, 0, m 2]  -- The bottom offsets are fixed at c, 0, c.
  Sum.elim m (Sum.elim
    -- Rail edge e = (rail, j) joins zero-based vertices j (castSucc) and j + 1 (succ).
    (fun e ↦ x (e.1, e.2.castSucc) + x (e.1, e.2.succ))
    (Sum.elim (fun j ↦ x (false, j) + x (true, j))
      (fun v ↦ x v + if v.1 then bottom v.2 else top (p v.2))))

variable {ℓ : ℕ}

/-- Lemma D.48. With items numbered from zero, delete the first and the last. -/
def MiddleItem (i : Fin ℓ) : Prop := 0 < i.val ∧ i.val + 1 < ℓ

/-- Lemma D.48. Every remaining position in the lane of α is before every one
in the lane of β. Either this or its reverse means the two convex hulls are disjoint. -/
def LaneBefore {O : Type} (p : Fin ℓ → O → ℤ) (lane : Setoid O) (α β : O) : Prop :=
  ∀ γ δ, lane.r γ α → lane.r δ β →
    ∀ i j, MiddleItem i → MiddleItem j → p i γ < p j δ

/-- Lemma D.48. The items of the lane form successive blocks, in the forward
direction if increasing is true and in the reverse direction otherwise. -/
def LaneOrder {O : Type} (p : Fin ℓ → O → ℤ) (lane : Setoid O) (α : O)
    (increasing : Bool) : Prop :=
  ∀ β γ, lane.r β α → lane.r γ α → ∀ i j, MiddleItem i → MiddleItem j → i < j →
    if increasing then p i β < p j γ else p j γ < p i β

end GroupOptimization.DeltaModularIP.BinaryCharts
