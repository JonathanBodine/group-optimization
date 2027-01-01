import GeneralDeltaChallenges.AstraPrepare
import GeneralDeltaChallenges.AstraRegions
import GeneralDeltaChallenges.AstraTraceBases

/-! # Theorem 11.3. Three terminals, the two TU trace bases and the exact minor set. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

variable {n : ℕ} (F : Frame n)

variable (R : Result F) {s : ℕ} (e : Fin (verts F).card ⊕ Fresh R.net ≃ Fin s)

def listing (x : Bundle (width F) × Fin 3) :=
  graphCol (panel F) R.net e (.inl x)

abbrev family := blocks (panel F) R.net e

abbrev Label := Splice.Col (Y := Empty) R.net

/-- The bijection in this definition is fixed by the original column
partition and the labels emitted by the replacement networks. -/
structure Done (d : Fin n ≃ Label F R) : Prop where
  named : ⇑d.symm = pos F ∘ physical R.net
  distinct : ∀ i, Injective (site ∘ assign (panel F) R.net e i)
  catalogue : Region.Describes (family F R e) (listing F R e)
  tu : (privateMat (family F R e) Empty).IsTotallyUnimodular
  rowSpace : Display.space ((expanded (family F R e)
    (0 : Matrix (Fin s) Empty ℚ)).submatrix id d) = F.space
  kernel : ∀ z, ((expanded (family F R e)
    (0 : Matrix (Fin s) Empty ℚ)).submatrix id d) *ᵥ z = 0 ↔ z ∈ dual F.space
  spectra : Region.Each (family F R e) (listing F R e)

/-- Dense lists allow ungrounded inputs as well. Ground and unused sites
may be added before reduction. Rank zero uses a zero trace. The archive
includes the closing price. SingleTrace verifies the basis with it dropped.
The algorithm writes both bases and never computes a packing number. -/
def ThreeTerminals : Prop :=
  Paper.S6.Charts.Both ∧ Traces ∧ SingleTrace ∧ ∀ {Ω : Type} {n : Ω → ℕ} (F : ∀ i, Frame (n i)),
    (∀ i, Coupled (F i)) →
    ∃ R : ∀ i, Result (F i), BitData (fun i ↦ source (F i)) (fun i ↦ (R i).data (F i)) ∧
      ∀ i, LocalData (F i) (R i) ∧
        ∃ d : Fin (n i) ≃ Label (F i) (R i),
          ∀ {s : ℕ} (e : Fin (verts (F i)).card ⊕ Fresh (R i).net ≃ Fin s),
            Done (F i) (R i) e d

end GroupOptimization.GeneralDeltaIP.Astra.Three
