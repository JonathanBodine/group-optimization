import GeneralDeltaChallenges.Paper3WallProgram
import GeneralDeltaChallenges.Paper3WallAlgorithm
import GeneralDeltaChallenges.BinaryCode

/-! # The graph operations in the arithmetic reduction

All graphs have finite indexed vertices and physical edge labels. The
original label set may include coordinates outside the initial wall.
Those entries are never consulted by the recursive search. A square is
represented by one membership mask per grid point.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph Wall Replication Relations Function OddPivot

structure Host where
  N : ℕ
  v : ℕ
  t : ℕ
  ht : 2 ≤ t
  a : Fin N → Fin v
  b : Fin N → Fin v

structure Node (G : Host) (k : ℕ) where
  n : ℕ
  f : Fin n → Fin G.N
  inj : Injective f
  grid : Search.Square (G.a ∘ f) (G.b ∘ f) (Search.stage G.t k)

variable {G : Host} {k : ℕ}

def bags {m v : ℕ} (R : Grid.Vertex m → Set (Fin v)) :=
  Value.vec (m+1) fun i ↦ .vec (m+1) fun j ↦ .mask (R (i,j)).toFinset

def Host.data (G : Host) :=
  Value.pair (.pair (.idx G.v) (.idx G.t)) (.pair (indices G.a) (indices G.b))

def Node.data (u : Node G k) :=
  Value.pair G.data (.pair (indices u.f) (bags u.grid.val))

def Node.space (u : Node G k) := graph (G.a ∘ u.f) (G.b ∘ u.f)

structure Crop (u : Node G (k+1)) where
  n : ℕ
  keep : Fin n → Fin u.n
  inj : Injective keep
  grid : Search.Square (G.a ∘ u.f ∘ keep) (G.b ∘ u.f ∘ keep) (Search.stage G.t k)

def Crop.child {u : Node G (k+1)} (c : Crop u) : Node G k :=
  ⟨c.n,u.f ∘ c.keep,u.inj.comp c.inj,c.grid⟩

def Crop.data {u : Node G (k+1)} (c : Crop u) := Value.pair (indices c.keep) (bags c.grid.val)

structure Route (u : Node G 0) where
  M : Mapping (G.a ∘ u.f) (G.b ∘ u.f) Set.univ (lo G.t) (hi G.t)
  l : ℕ
  order : Fin l ≃ Subdivision.Steps M.d

def directed {l n v : ℕ} (f : Fin l → Fin n) (a b : Fin l → Fin v) :=
  Value.pair (indices f) (.pair (indices a) (indices b))

namespace Route
variable {u : Node G 0} (R : Route u)
def label := R.M.steps ∘ R.order
def tail := R.M.nodes ∘ Subdivision.source (lo G.t) R.M.d ∘ R.order
def head := R.M.nodes ∘ Subdivision.target (hi G.t) R.M.d ∘ R.order
def data := indices R.label
end Route

/-- The graph part takes no rational input. Only the balanced crop
operation receives a binary word on the current edge set. -/
def BalanceCode : Prop :=
  ∀ k : ℕ, ∀ {Ω : Type} {E : Env Ω} {G : Ω → Host} {u : ∀ i, Node (G i) (k+1)}
    {w : ∀ i, Bits (Fin (u i).n)},
    (SP E fun i ↦ (u i).data) → (SP E fun i ↦ BinaryCode.vector (w i)) →
    ∃ c : ∀ i, Crop (u i), (SP E fun i ↦ (c i).data) ∧
      ∀ i, ∃ y ∈ (u i).space, Set.EqOn y (w i) (Set.range (c i).keep)

def RouteCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {G : Ω → Host} {u : ∀ i, Node (G i) 0},
    (SP E fun i ↦ (u i).data) → ∃ R : ∀ i, Route (u i), SP E fun i ↦ (R i).data

/-- Physical edge and endpoint indices followed by the sign vector.
The step order is arbitrary but common to all four outputs. Endpoint
order is inherited from the input. The sign is relative to that order,
so the returned tuples give the signed graph without any hidden
orientation choices. The last conjunct identifies the same space with
the path presentation using the intrinsic subdivision directions. -/
def solved (G : Host) (L : Submodule ℚ (Fin G.N → ℚ)) (out : Value) (X : Set (Fin G.N)) :=
  ∃ (M : Mapping G.a G.b X (lo G.t) (hi G.t)) (l : ℕ)
    (e : Fin l ≃ Subdivision.Steps M.d) (s : Fin l → Bool),
    out = .pair (directed (M.steps ∘ e) (G.a ∘ M.steps ∘ e) (G.b ∘ M.steps ∘ e))
      (.vec l fun j ↦ .bit (s j)) ∧
    copies L (M.steps ∘ e) = (Subdivision.tension ℚ (G.a ∘ M.steps ∘ e)
      (G.b ∘ M.steps ∘ e)).map (RationalWall.turn s) ∧
    ∃ p, copies L M.steps = RationalWall.signed M.d p

def Reduction : Prop :=
  BalanceCode → RouteCode →
  ∀ D B : ℕ, ∀ {Ω : Type} {E : Env Ω} {G : Ω → Host} {u : ∀ i, Node (G i) (2*D+2*B)}
    {r : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (G i).N) ℤ},
    (SP E fun i ↦ (u i).data) → (SP E fun i ↦ .integerMatrix (H i)) →
    (∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) →
    (∀ i, Binary.distance (copies (Saturation.modTwo (Cap.rowSpace (H i))) (u i).f) (u i).space ≤ B) →
    ∃ out, SP E out ∧ ∀ i, solved (G i) (Cap.rowSpace (H i)) (out i) (Set.range (u i).f)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
