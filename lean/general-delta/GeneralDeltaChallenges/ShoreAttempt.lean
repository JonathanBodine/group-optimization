import GeneralDeltaChallenges.ShoreIndex
import GeneralDeltaChallenges.PortStack

/-! # A signed comparison from an encoded partition -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}
variable {f r t : ℕ}

def covering (L : Rational n) (S : Family n) (k : ℕ) :=
  ∃ W : Space n, distance (modTwo L) W ≤ k ∧ graphic L W S

def exponent (h k : ℕ) := ThreeRead.cost h (RecoverGraph.limit (2*k))
def radius (h k : ℕ) := ThreeRead.radius h (RecoverGraph.limit (2*k))

def data (S : Family n) (D : Boards (Domain S) p)
    (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ) :=
  Value.pair (masks S) (.pair (blocks S D) (.pair F.encode (F.result A)))

def supplied (q n : ℕ) (X : Rational n) (y : Value) :=
  ∃ (S : Family n) (p : Fin n → ℕ) (D : Boards (Domain S) p)
    (e : Fin n ≃ Cells S) (f t : ℕ) (F : PortMap.Panel n (n*3) f) (A : Matrix (Fin (n*3)) (Fin t) ℤ),
    Partition S ∧ (∀ i, (D i).Valid) ∧ ⇑e.symm = physical S ∧
    panelMatches D (ports n) e F ∧
    (∀ j, Gain.Reading.Simple (A j)) ∧ Gain.Reading.grounded A ∧
    Stable.Clause.Packing (Gain.Reading.physical A) q ∧
    allowed ℚ D (copies (Actual.readings ℚ A) (ports n).symm) ∧
    Stack F A ∧ X = F.space A ∧ Flow.WingFamily q n X ∧
    Cap.rho X ≤ 2^q ∧ ThreeRead.dyadic X ∧ y = data S D F A

def answer (h k : ℕ) (L : Rational n) (S : Family n) (y : Value) :=
  (¬ covering L S k ∧ y = noResult) ∨
  ∃ (X : Rational n) (z : Value), distance L X ≤ radius h k ∧
    supplied (exponent h k) n X z ∧ y = withResult z

def wrap (S : Family n) (D : Boards (Domain S) p) (F : PortMap.Panel n (n*3) f) (y : Value) :=
  match y with
  | .pair (.bit true) z => withResult (.pair (masks S) (.pair (blocks S D) (.pair F.encode z)))
  | _ => noResult

def Assemble : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Family (n i)}
    {p : ∀ i, Fin (n i) → ℕ} {D : ∀ i, Boards (Domain (S i)) (p i)} {e : ∀ i, Fin (n i) ≃ Cells (S i)},
    SP E (fun i ↦ masks (S i)) → SP E (fun i ↦ blocks (S i) (D i)) →
    (∀ i, ⇑(e i).symm = physical (S i)) → (∀ i j, p i j ≤ (S i j).card) →
    ∃ (f : Ω → ℕ) (F : ∀ i, PortMap.Panel (n i) (n i * 3) (f i)),
      SP E (fun i ↦ (F i).encode) ∧ ∀ i,
        f i ≤ n i * n i ∧ panelMatches (D i) (ports (n i)) (e i) (F i)

def Sound : Prop :=
  ∀ {n f r h k : ℕ} (S : Family n) {p : Fin n → ℕ} (D : Boards (Domain S) p)
    (e : Fin n ≃ Cells S) (F : PortMap.Panel n (n*3) f) (H : Matrix (Fin r) (Fin n) ℤ),
    Partition S → Correct (Cap.rowSpace H) S D → ⇑e.symm = physical S →
    panelMatches D (ports n) e F → Cap.rho (Cap.rowSpace H) ≤ h →
    Cap.rho (Cap.rowSpace (H * F.X)) ≤ h ∧
      ∀ y, F.answer h (2*k) H y → answer h k (Cap.rowSpace H) S (wrap S D F y)

def Attempt : Prop :=
  ∀ h k {Ω : Type} {src : Ω → Value} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) → BitData src (fun i ↦ masks (S i)) →
    (∀ i, Partition (S i) ∧ Fitted (Cap.rowSpace (H i)) (S i) ∧ Cap.rho (Cap.rowSpace (H i)) ≤ h) →
    BitRun src (fun i ↦ answer h k (Cap.rowSpace (H i)) (S i))

def Approximate : Prop :=
  ∀ {n h k : ℕ} (S : Family n) (L : Rational n),
    Partition S → Fitted L S → Cap.rho L ≤ h → covering L S k →
    ∃ (X : Rational n) (z : Value), distance L X ≤ radius h k ∧ supplied (exponent h k) n X z

end GroupOptimization.GeneralDeltaIP.Shore
