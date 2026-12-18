module

public import GroupOptimization.Positive.Trimming
public import GroupOptimization.Positive.Layers

/-!
# Local choice tables for positive-set transversals

Paper I, Theorem 6.1 and Appendix C. Each table reads at most `d` chains. Its pattern
records the trace on each support. Traces on a fixed support must be linearly ordered
by inclusion, so two realized prefixes agree exactly when their lengths agree.
Shorter tables can be padded by empty supports. Different supports may overlap.

The table interface is relational. Finiteness of the lists of options is unnecessary
for the structural theorem. In particular there is no minimization of real penalties.
The base label may be any modular valuation, including a fixed offset plus a sum of
element labels. Only the active table indices in `J` matter.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] {d : ℕ}
variable {L : Finset (Finset V)} {F : Finset V → ℝ} {J : Finset ι}

/-- Label conservation under meet and join. There is no normalization requirement. -/
def Modular (L : Finset (Finset V)) (a : Finset V → G) : Prop :=
  ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → a (X ∩ Y) + a (X ∪ Y) = a X + a Y

/-- The base labels in the manuscript are modular. -/
theorem offset_modular (L : Finset (Finset V)) (a₀ : G) (a : V → G) :
    Modular L (fun X ↦ a₀ + ∑ v ∈ X, a v) := by
  intro X Y _ _
  dsimp only
  rw [add_add_add_comm, add_comm (∑ v ∈ X ∩ Y, a v), Finset.sum_union_inter, add_add_add_comm]

/-- Traces on a support are totally ordered, as for initial segments of a chain. -/
def Ordered (L : Finset (Finset V)) (C : Finset V) : Prop :=
  ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ∩ C ⊆ Y ∩ C ∨ Y ∩ C ⊆ X ∩ C

/-- One table per active index. The default at a pattern is a label of zero penalty. -/
structure Menu (V G ι : Type*) (d : ℕ) where
  chain : ι → Fin d → Finset V
  base : Finset V → G
  offer : ι → Finset V → G → ℝ → Prop
  defaultLabel : ι → Finset V → G

/-- The slack available to each individual table. -/
def slack (F : Finset V → ℝ) (X Y : Finset V) : ℝ :=
  F (X ∩ Y) + F (X ∪ Y) - F X - F Y

namespace Menu

variable (M : Menu V G ι d)

/-- Trace equality is the pattern equivalence used by each table. -/
def Same (j : ι) (X Y : Finset V) : Prop :=
  ∀ i, X ∩ M.chain j i = Y ∩ M.chain j i

/-- Total label for a list of choices. -/
def value (J : Finset ι) (X : Finset V) (a : ι → G) : G :=
  M.base X + ∑ j ∈ J, a j

/-- Total default label. -/
def total (J : Finset ι) (X : Finset V) : G :=
  M.value J X (fun j ↦ M.defaultLabel j X)

/-- Independent choices at the active indices. -/
def Choices (J : Finset ι) (X : Finset V) (a : ι → G) (p : ι → ℝ) : Prop :=
  ∀ j ∈ J, M.offer j X (a j) (p j)

/-- Validity at realized patterns, with the uncrossing condition imposed separately
at each table. The same table need not use the same choices in different uncrossings. -/
structure Valid (L : Finset (Finset V)) (J : Finset ι) (F : Finset V → ℝ) : Prop where
  modular : Modular L M.base
  ordered : ∀ j ∈ J, ∀ i, Ordered L (M.chain j i)
  depends : ∀ j ∈ J, ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → M.Same j X Y →
    M.defaultLabel j X = M.defaultLabel j Y ∧ M.offer j X = M.offer j Y
  nonneg : ∀ j ∈ J, ∀ ⦃X a p⦄, X ∈ L → M.offer j X a p → 0 ≤ p
  defaults : ∀ j ∈ J, ∀ ⦃X⦄, X ∈ L → M.offer j X (M.defaultLabel j X) 0
  uncross : ∀ j ∈ J, ∀ ⦃X Y a b p q⦄, X ∈ L → Y ∈ L →
    M.offer j X a p → M.offer j Y b q →
      ∃ u v r s, M.offer j (X ∩ Y) u r ∧ M.offer j (X ∪ Y) v s ∧
        u + v = a + b ∧ r + s ≤ p + q + slack F X Y

/-- Positive net reward precludes any label from the forbidden set. -/
def Safe (L : Finset (Finset V)) (J : Finset ι) (F : Finset V → ℝ) (Z : Finset G) : Prop :=
  ∀ X ∈ L, ∀ a p, M.Choices J X a p → M.value J X a ∈ Z → F X ≤ ∑ j ∈ J, p j

/-- The default tuple is admissible at every realized set. -/
theorem Valid.default_choices {M : Menu V G ι d} (h : M.Valid L J F) {X : Finset V} (hX : X ∈ L) :
    M.Choices J X (fun j ↦ M.defaultLabel j X) (fun _ ↦ 0) :=
  fun j hj ↦ h.defaults j hj hX

/-- Safety in particular applies to the total default label. -/
theorem Safe.default_le {M : Menu V G ι d} {Z : Finset G} (hs : M.Safe L J F Z)
    (h : M.Valid L J F) {X : Finset V} (hX : X ∈ L) (hZ : M.total J X ∈ Z) : F X ≤ 0 := by
  simpa using hs X hX _ _ (h.default_choices hX) hZ

/-- Restrict the domain without changing any pattern or penalty. -/
theorem Valid.restrict {M : Menu V G ι d} (h : M.Valid L J F)
    {D : Finset (Finset V)} (hs : D ⊆ L) : M.Valid D J F where
  modular := fun _ _ hx hy ↦ h.modular (hs hx) (hs hy)
  ordered := fun j hj i _ _ hx hy ↦ h.ordered j hj i (hs hx) (hs hy)
  depends := fun j hj _ _ hx hy ↦ h.depends j hj (hs hx) (hs hy)
  nonneg := fun j hj _ _ _ hx ↦ h.nonneg j hj (hs hx)
  defaults := fun j hj _ hx ↦ h.defaults j hj (hs hx)
  uncross := fun j hj _ _ _ _ _ _ hx hy ↦ h.uncross j hj (hs hx) (hs hy)

end Menu

/-- The additive transversal depth in Paper I, Theorem 1.2. -/
def depth (m : ℕ) : ℕ := 12 * (m - 1)

/-- Smaller threshold for the alternative scale argument. Equation (6.2) uses Tables.nu. -/
def threshold (m d : ℕ) : ℕ := m + depth m + 2 * d * m

/-- Stronger internal bound using the smaller threshold. Equation (6.2) uses Tables.beta. -/
def bound (m d z : ℕ) : ℕ := (m - z) * (d + 2 * threshold m d)

/-- The induction assertion at one forbidden set. -/
def BoundAt (V ι : Type*) [DecidableEq V] {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) (Z : Finset G) : Prop :=
  ∀ (L : Finset (Finset V)) (J : Finset ι) (F : Finset V → ℝ) (M : Menu V G ι d),
    UnionInterClosed L → ∅ ∈ L → RewardSupermodular L F → F ∅ = 0 → M.Valid L J F → M.total J ∅ = 0 →
    0 ∈ Z → M.Safe L J F Z →
    ∃ P : Finset V, P.card ≤ bound (Fintype.card G) d Z.card ∧
      ∀ X ∈ L, 0 < F X → (X ∩ P).Nonempty

/-- A stronger form of Theorem 6.1 for abstract menus, including arity zero. -/
def LocalTransversal (V G ι : Type*) [DecidableEq V] [AddCommGroup G] [Fintype G] (d : ℕ) : Prop :=
  ∀ Z : Finset G, BoundAt V ι d Z

end GroupOptimization.Positive.Local
