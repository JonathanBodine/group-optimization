import GeneralDeltaChallenges.Paper4Center
import GeneralDeltaChallenges.Paper2TUTrees

/-! # Lemma 10.5. Center and branch matrices

Use the machine format of Paper.S4.Center. Sites reserve all native
labels and all slots. Only the sites in ground are actual elements.
Outputs for all centers are tabulated in a single bit computation.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose

open GroupSFM.Machine Binary PortChart Paper.S4 Paper.S4.Center
open Paper.S4.Pruning (Tree)
open scoped Classical

variable {e n m k : ℕ}

def ground (A : Tree n m k) (u : Fin m) (D : Bundle A u) : Set (Sites n k) :=
  label k '' (↑(native A u) : Set (Fin n)) ∪
    {a | ∃ j, A.meets u j ∧ ∃ i : Fin 3, i.val < count (D j).d ∧ a = slot n j i}

def ten := (BinaryMatroids.tableau BinaryMatroids.r10Block).map (Int.castRingHom Bin)

/-- Repeat all ten columns, padding the unused positions with zeros. -/
def parallel (E : Set (Fin n)) (V : DisplayTree.Space n) :=
  ∃ f : Fin n → Fin 10, (∀ a, ∃ i ∈ E, f i = a) ∧
    ∀ x, x ∈ V ↔ ∃ y ∈ BinaryCode.space ten, E.indicator (y ∘ f) = x

def exception (A : Tree n m k) (u : Fin m) (D : Bundle A u)
    (V : PortChart.Space (Sites n k)) :=
  Module.finrank Bin V = 5 ∧ (∀ j, A.meets u j → (D j).d ≤ 1) ∧
    parallel (ground A u D) V

def zeta (d : ℕ) (s : Triple) : Triple :=
  if d = 0 then 0 else if d = 1 then ![s 0,0,0]
  else ![s 0 + s 2,s 1 + s 2,s 0 + s 1]

/-- The kernel condition in real and port coordinates. Readings outside
the actual slots are zero, so the three-position dot product just ignores
any extra entries of s. Recoding may reorder the three resulting edges. -/
def recodes (D U : Wing e) :=
  ∃ π : Equiv.Perm (Fin 3), (D.d ≤ 1 → π = Equiv.refl _) ∧
    ∀ z t, U.reads z t ↔ ∃ s : Triple,
      (∀ x a, D.reads x a → x ⬝ᵥ z + a ⬝ᵥ s = 0) ∧ zeta D.d s ∘ π = t

def reversed (A : Tree n m k) (u : Fin m) (D : Bundle A u) (W : DisplayTree.Space n) :=
  ∀ j, A.meets u j → ∃ H, Valid W (A.away u j) H ∧ recodes H (D j)

def result (A : Tree n m k) (u : Fin m) (W : DisplayTree.Space n) (y : Value) :=
  ∃ (D : Bundle A u) (p : Bool) (V : PortChart.Space (Sites n k)),
    View A u D (mode W p) V ∧ (p = true → reversed A u D W) ∧
    ((p = false ∧ exception A u D V ∧
      ∃ (r : ℕ) (M : Matrix (Fin r) (Sites n k) Bin),
        V = BinaryCode.space M ∧ y = encoded A u D p (.pair (.bit false) (BinaryCode.matrix M))) ∨
    ∃ (b : ℕ) (G : Mark.Ends (Sites n k) (Fin b)),
      V = Mark.tension G ∧ network A u D G ∧
      y = encoded A u D p (.pair (.bit true) (PathTest.graph G.tail G.head)))

def accept (C : ℕ) (i : Input) (y : Value) :=
  ∃ (m k : ℕ) (A : Tree i.n m k) (out : Fin m → Value),
    m ≤ C * i.n ∧ (∀ j, cutOrder (Binary.rowSpace i.T) (↑(A.side j)) ≤ 2) ∧
    (∀ u, result A u (Binary.rowSpace i.T) (out u)) ∧ y = .pair A.encode (.vec m out)

def Construction : Prop := ∃ C, BitRun Center.Input.source (accept C)

end GroupOptimization.GeneralDeltaIP.Astra.Stars.Expose
