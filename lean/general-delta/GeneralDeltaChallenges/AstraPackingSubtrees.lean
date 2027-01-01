import GeneralDeltaChallenges.Paper2TUTrees

/-! # Actual trace coordinates at all the tree interfaces -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Joins
open Matrix Finset StarRefinement LaminarTrees Paper.S2.Assembly
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {n : ℕ} {o : Output} {s : Finset (Index o)}

structure Triple (E : Type) where
  a : E
  b : E
  c : E
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

def Triple.has (t : Triple E) (j : E) := j = t.a ∨ j = t.b ∨ j = t.c

def Triple.cycle (t : Triple E) (x y : E → ℤ) :=
  y t.a = x t.c - x t.a ∧ y t.b = x t.a - x t.b ∧ y t.c = x t.b - x t.c

/-- Slots that do not occur in a virtual triangle keep their values.
These include all real labels and all singleton traces. -/
def Copies (T : J → Triple E) (x y : E → ℤ) :=
  (∀ j, (T j).cycle x y) ∧ (∀ e, (∀ j, ¬(T j).has e) → x e = y e)

abbrev Slot (o : Output) (s : Finset (Index o)) := ↥(labels o s)
abbrev Links (o : Output) (s : Finset (Index o)) := ↥(s.biUnion (triples o))

def Ordered (T : Links o s → Triple (Slot o s)) :=
  ∀ j, j.val.keys = [(T j).a.val,(T j).b.val,(T j).c.val]

/-- Signs put the ordered triangle into a common orientation. At either
end the original local values are then multiplied by one sign for that
whole triangle, so its trace changes by the same sign. -/
def Aligned (T : Links o s → Triple (Slot o s)) (α : Slot o s → ℤ) :=
  (∀ e, α e = 1 ∨ α e = -1) ∧ (∀ e, (∀ j, ¬(T j).has e) → α e = 1) ∧
  ∀ (j : Links o s) (i : ↥s), ∃ a : ℤ, (a = 1 ∨ a = -1) ∧
    ∀ k, (T j).has (column o s i k) →
      signed ((bag o i.val).neg k) (α (column o s i k)) = a

/-- Each bag can have its own representative of the shared traces.
On slots outside a bag its representative is unused. -/
def CoupledTraces (T : Links o s → Triple (Slot o s)) (α y : Slot o s → ℤ) :=
  ∀ i : ↥s, ∃ x : Slot o s → ℤ, Copies T x y ∧ (data o i.val).matrix *ᵥ
    (fun k ↦ signed ((bag o i.val).neg k) (α (column o s i k) * x (column o s i k))) = 0

/-- Arbitrary collections of bags, including rooted subtrees. A link
meeting the collection is kept once, including every boundary link. -/
def Subtrees : Prop :=
  ∀ (o : Output) (n : ℕ), o.tree.proper n →
    (∀ i : Index o, BagSpec o.tree (bag o i) (o.extra i)) →
    ∀ s : Finset (Index o), ∃ (T : Links o s → Triple (Slot o s)) (α : Slot o s → ℤ)
      (M : Matrix (Rows o s ⊕ Links o s) (Slot o s) ℤ),
      Ordered T ∧ Aligned T α ∧ M.IsTotallyUnimodular ∧
        ∀ y, M *ᵥ y = 0 ↔ CoupledTraces T α y

end GroupOptimization.GeneralDeltaIP.AstraPacking.Joins