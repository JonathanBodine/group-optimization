import GroupOptimization.Verifier.Local

/-!
# A sufficient shape for signed projection

A checker need only verify that every overlap uses a link, that links
separate, and that every large overlap can toggle its common parity.
It need not check matroid connectivity, proper sum endpoints or the
laminarity of physical shores.
-/

namespace GroupOptimization.Verifier

open StarRefinement Polyhedra Matrix

/-- A common circuit line usable in integer coordinates. -/
def Toggle (T : SumTree) (l : Link) : Prop :=
  ∃ w : Vector, Ker T w ∧ (∀ a ∈ l.keys, w a % 2 = 1) ∧ ∀ a ∉ l.keys, w a = 0

/-- A cut separating just the specified link. -/
def Separates (T : SumTree) (l : Link) : Prop :=
  ∃ c : ℕ → Bool, c l.left ≠ c l.right ∧
    ∀ k ∈ T.links, k ≠ l → c k.left = c k.right

/-- An unoriented link. -/
def Joins (l : Link) (i j : ℕ) : Prop :=
  (l.left = i ∧ l.right = j) ∨ (l.left = j ∧ l.right = i)

structure Shape (T : SumTree) (n : ℕ) : Prop where
  ids : ∀ b ∈ T.bags, ∀ c ∈ T.bags, b.id = c.id → b = c
  inj : ∀ b ∈ T.bags, Function.Injective b.label
  valid : ∀ b ∈ T.bags, Valid b.rep
  overlap : ∀ b ∈ T.bags, ∀ c ∈ T.bags, b.id ≠ c.id → ∀ a ∈ b.labels, a ∈ c.labels →
    ∃ l ∈ T.links, Joins l b.id c.id ∧ a ∈ l.keys
  separates : ∀ l ∈ T.links, Separates T l
  length : ∀ l ∈ T.links, l.keys.length ≤ 3
  fresh : ∀ l ∈ T.links, ∀ a ∈ l.keys, n ≤ a
  toggle : ∀ l ∈ T.links, 2 ≤ l.keys.length → Toggle T l

/-- At most one coordinate of the link is odd. -/
def Sparse (T : SumTree) (x : Vector) : Prop :=
  ∀ l ∈ T.links, ∀ a ∈ l.keys, ∀ b ∈ l.keys, x a % 2 = 1 → x b % 2 = 1 → a = b

/-- A positive multiple suffices for checking a lift of a free vector. -/
def Lifts (T : SumTree) (p : ℕ) {n : ℕ} (v : Vec ℤ n) (q : ℕ) : Prop :=
  0 < q ∧ ∃ x, Ker T x ∧ ∀ j, x (p + j.val) = (q : ℤ) * v j

/-- The right block of the glued kernel projects onto a full-rank
sublattice. The left block is minus the prescribed linear image. -/
structure Projection (T : SumTree) {p n : ℕ} (A : Mat ℤ p n) : Prop where
  spans : ∀ j, ∃ q, Lifts T p (fun k : Fin n ↦ if k = j then 1 else 0) q
  equations : ∀ x, Ker T x → ∀ i, x i.val + (A *ᵥ fun j ↦ x (p + j.val)) i = 0

end GroupOptimization.Verifier
