import GeneralDeltaChallenges.AstraSystems
import GeneralDeltaChallenges.AstraApproximation

/-! # Lemma 3.3. Group the factors according to their row or kernel polarity. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits
open Approx


variable {n : ℕ}


/-- One nonempty direct summand. The integer q is only a certificate. -/
structure Factor (n : ℕ) where
  m : ℕ
  labels : Fin m → Fin n
  p : Bool
  F : Frame m
  q : ℕ

namespace Factor

variable (P : Factor n)

def carrier := univ.image P.labels
def data := sheet P.carrier P.p P.F
def legal := 0 < P.m ∧ StrictMono P.labels ∧ Coupled P.F ∧ Independent P.F ∧ P.F.packing P.q
abbrev Rows := Fin P.F.t ⊕ Fin P.F.f
def mat := (overQ P.F.P).fromRows (overQ P.F.M)

end Factor

abbrev Bundle (n : ℕ) := Finset (Factor n)

namespace Bundle

variable (S : Bundle n)

def side (b : Bool) : Bundle n := S.filter fun P ↦ P.p = b
def support := S.biUnion Factor.carrier
abbrev Row := (i : ↥S) × i.val.Rows
abbrev Col := (i : ↥S) × Fin i.val.m
abbrev Vertex := (i : ↥S) × Fin i.val.F.t

def label (i : S.Col) := i.1.val.labels i.2

/-- Disjoint copies of the rows and of the vertices. There are no
cross-component entries, and the blocks retain their original lists. -/
def system : Matrix S.Row S.Col ℚ := blockDiagonal' fun i : ↥S ↦ i.val.mat

def consistent (v : Finset S.Vertex) :=
  ∀ i : ↥S, i.val.F.balanced (univ.filter fun j ↦ (⟨i,j⟩ : S.Vertex) ∈ v)

def packing (K : ℕ) :=
  ∀ {r : ℕ} (v : Fin r → Finset S.Vertex), Pairwise (fun i j ↦ Disjoint (v i) (v j)) →
    (∀ i, ¬ S.consistent (v i)) → r ≤ K

def reads (x : Fin n → ℚ) (b : Bool) :=
  if b then S.system *ᵥ (x ∘ S.label) = 0 else ∃ z, z ᵥ* S.system = x ∘ S.label

def represents (R : Rational n) (b : Bool) (K : ℕ) :=
  Injective S.label ∧ Set.range S.label = ↑S.support ∧
  LinearIndependent ℚ S.system.row ∧ Cap.rho (project R (↑S.support)) ≤ 2^K ∧
  ∀ x, restrictCoords ℚ (↑S.support) x ∈ project R (↑S.support) ↔ S.reads x b

end Bundle

/-- Each sheet starts with a mask, followed by the polarity and the frame.
At the least label in the mask, retain a reference to that sheet on the
appropriate side. The two arrays are sparse block-diagonal descriptions.
The cost below counts a header inspection, a pass over the mask and
a pointer write, once for each label per side. -/
def scan (b : Bool) (i : ℕ) : Value → Option Value × ℕ
  | u@(.pair (.vec m f) (.pair (.bit p) _)) =>
    let first := (List.finRange m).all fun j ↦
      decide (i ≤ j.val) || (match f j with | .bit true => false | _ => true)
    (if b == p && first then some u else none,m+2)
  | _ => (none,1)

def Interface : Prop :=
  ∀ {n q K : ℕ} {R : Rational n} {out : Fin n → Value},
    Factors out id q R → q ≤ K → ∃ S : Bundle n,
      (∀ P ∈ S, P.legal) ∧ S.packing K ∧
      (S.side false).support ∪ (S.side true).support = univ ∧
      Disjoint (S.side false).support (S.side true).support ∧
      (∀ x, x ∈ R ↔ (S.side false).reads x false ∧ (S.side true).reads x true) ∧
      ∀ b, (S.side b).represents R b K ∧
        (∀ P ∈ S.side b, ∃! i : Fin n, i ∈ P.carrier ∧ (scan b i.val (out i)).1 = some P.data) ∧
        (∀ (i : Fin n) y, (scan b i.val (out i)).1 = some y → ∃ P ∈ S.side b, i ∈ P.carrier ∧ y = P.data) ∧
        (∑ i : Fin n, (scan b i.val (out i)).2) ≤ (Value.vec n out).words

end GroupOptimization.GeneralDeltaIP.Astra.Systems
