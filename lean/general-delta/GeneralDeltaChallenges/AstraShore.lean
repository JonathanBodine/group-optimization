import GeneralDeltaChallenges.AstraBoxes
import GeneralDeltaChallenges.Sum

/-! # The interface of a shore, Lemmas 4.1 and 4.2 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary

abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Space (n : ℕ) := Submodule ℚ (Vec ℚ n)

variable {n : ℕ}

/-- Store a partial point at full length, with zeros on omitted coordinates. -/
def proj (L : Space n) (S : Mask n) := cutSum (S : Set (Fin n)) (project L S) ⊥
def sect (L : Space n) (S : Mask n) := cutSum (S : Set (Fin n)) (sectionSpace L S) ⊥
def pad {R : Type} [Zero R] (S : Mask n) (x : Vec R n) := (S : Set (Fin n)).indicator x

def Aff (L : Space n) (a : Vec ℚ n) (S : Mask n) (x : Vec ℚ n) :=
  x - pad S a ∈ proj L S

def InBox (S : Mask n) (l u x : Vec ℤ n) :=
  ∀ i ∈ S, l i ≤ x i ∧ x i ≤ u i

def Width (S : Mask n) (l u : Vec ℤ n) (W : ℕ) :=
  ∀ j ∈ S, u j - l j ≤ (W : ℤ)

def Point (L : Space n) (a : Vec ℚ n) (S : Mask n) (l u x : Vec ℤ n) :=
  Aff L a S (intVec ℚ x) ∧ InBox S l u x

def Same (L : Space n) (x y : Vec ℤ n) := intVec ℚ x - intVec ℚ y ∈ L

/-- At most b classes, expressed without choosing representatives. -/
def Count (L : Space n) (a : Vec ℚ n) (S : Mask n) (W b : ℕ) :=
  ∀ l u, Width S l u W → ∀ {d} (x : Fin d → Vec ℤ n),
    (∀ i, Point L a S l u (x i)) → (∀ i j, Same L (x i) (x j) → i = j) → d ≤ b

def omega (L : Space n) (a : Vec ℚ n) (S : Mask n) (W : ℕ) :=
  sInf {b | Count L a S W b}

def small {m} (Q : Mat ℤ m n) (c : ℕ) := ∀ j i, (Q j i).natAbs ≤ c

/-- Equations are evaluated on zero-extended vectors. The entries on
the complement can always be taken to be zero. -/
def Light (L : Space n) (S : Mask n) (c : ℕ) :=
  ∃ (m : ℕ) (Q : Mat ℤ m n), small Q c ∧
    ∀ x, pad S x = x → (overQ Q *ᵥ x = 0 ↔ x ∈ L)

def Detects (L : Space n) (S : Mask n) {m} (Q : Mat ℤ m n) :=
  ∀ x ∈ proj L S, overQ Q *ᵥ x = 0 ↔ x ∈ L

/-- A tuple of right-hand sides specifies one linear system. Each
consistent system gives a whole affine fiber and one solve suffices
for its anchor. Here all tuples are consistent over the rationals. -/
def Lists (L : Space n) (a : Vec ℚ n) (S : Mask n) (l u : Vec ℤ n)
    (W c : ℕ) {m} (Q : Mat ℤ m n) :=
  let k := cutOrder L S
  let b := 1 + n*c*W
  ∃ (rows : Fin k → Fin m) (start : Vec ℤ k),
    let A := Q.submatrix rows id
    (∀ z : Fin k → Fin b, ∃ p : Vec ℚ n, ∀ x : Vec ℚ n,
      (Aff L a S x ∧ overQ A *ᵥ x = fun j ↦ (start j : ℚ) + (z j).val) ↔ x - p ∈ sect L S) ∧
    ∀ x, Point L a S l u x → ∃ z : Fin k → Fin b,
      A *ᵥ x = fun j ↦ start j + (z j).val

def Counting : Prop :=
  ∀ {n m : ℕ} (L : Space n) (a : Vec ℚ n) (S : Mask n) (W c : ℕ)
    (Q : Mat ℤ m n), small Q c → Detects L S Q →
      Count L a S W ((1+n*c*W)^cutOrder L S) ∧
      ∀ l u, Width S l u W → Lists L a S l u W c Q

structure Box where
  I : RawBox
  l : Vec ℤ I.n
  u : Vec ℤ I.n

namespace Box

abbrev N (J : Box) := J.I.n
abbrev X (J : Box) := Vec ℤ J.N
abbrev Side (J : Box) := Mask J.N

variable (J : Box)

def fits (S : J.Side) := Point J.I.space J.I.a.val S J.l J.u
def price (x : J.X) := J.I.c ⬝ᵥ x
def tag (x : J.X) := evaluate J.I.L.γ x
def key (x y : J.X) := Same J.I.space x y ∧ J.tag x = J.tag y

/-- Labels are cached in actual table entries. -/
structure Entry where
  x : J.X
  label : J.I.L.G

structure Table where
  len : ℕ
  row : Fin len → J.Entry

structure Best (F : J.X → Prop) (T : J.Table) : Prop where
  valid : ∀ i, F (T.row i).x
  labels : ∀ i, (T.row i).label = J.tag (T.row i).x
  unique : ∀ i j, J.key (T.row i).x (T.row j).x → i = j
  covers : ∀ x, F x → ∃ i, J.key x (T.row i).x ∧ J.price x ≤ J.price (T.row i).x

def Good (S : J.Side) := J.Best (J.fits S)

def candidates (S : J.Side) (A B C : J.Table) (x : J.X) :=
  Aff J.I.space J.I.a.val S (intVec ℚ x) ∧
    ∃ i j k, x = (A.row i).x + (B.row j).x + (C.row k).x

end Box

structure Partition (S A B C : Mask n) : Prop where
  cover : S = A ∪ B ∪ C
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C

/-- Empty parts implement the cases of fewer than three inputs.
The second clause identifies both comparisons and the completion test
in the matrix notation of the paper. -/
def TableRule : Prop :=
  (∀ (J : Box) (S A B C : J.Side), Partition S A B C →
    ∀ (X Y Z T : J.Table), J.Good A X → J.Good B Y → J.Good C Z →
      J.Best (J.candidates S X Y Z) T → J.Good S T) ∧
  ∀ {n m} (L : Space n) (Q : Mat ℤ m n), LinearMap.ker (overQ Q).mulVecLin = L →
    (∀ x y, Same L x y ↔ Q *ᵥ x = Q *ᵥ y) ∧
    ∀ (S : Mask n) (a x : Vec ℚ n), pad S x = x →
      (Aff L a S x ↔ ∃ y : Vec ℚ n, pad S y = 0 ∧ overQ Q *ᵥ y = overQ Q *ᵥ a - overQ Q *ᵥ x)

end GroupOptimization.GeneralDeltaIP.Astra.Shore
