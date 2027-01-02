import TrimodularIP.BitCode.Interface
import TrimodularIP.SearchCode.PriceJob
import TrimodularIP.Algorithm.Slabs

/-! # Price and representative interfaces used by both denominators -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.FallbackCode

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open UnitBox TrimodularIP.Positive Finset Function
open scoped Classical

def Priced : Prop :=
  ∀ {Ω : Type} (K : Ω → ℕ) {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {v u : ∀ i, Point (n i)}
    {B : ∀ i, Mat ℤ (n i) (n i)} {D : ∀ i, Matrix ((X i).Tight (v i)) (Fin (n i)) ℤ}
    {t : Ω → ℤ} {w z H : ∀ i, Vec ℤ (n i)} {s : ∀ i, Query (m i)} {x : ∀ i, Fractions (m i)}
    {src : Ω → Value} {p : Ω → ℤ} {c : ∀ i, Fractions (m i)},
    Binary src (fun _ ↦ Seed.seed true) →
    Binary src (fun i ↦ (X i).encoded (w i)) →
    Binary src (fun i ↦ .rat (t i)) →
    Binary src (fun i ↦ .rats (s i)) →
    Binary src (fun i ↦ .integerMatrix (Pad.matrix (D i))) →
    Binary src (fun i ↦ .integerVector (H i)) →
    Binary src (fun i ↦ .fractions (x i)) →
    Binary src (fun i ↦ .idx (p i).natAbs) →
    Binary src (fun i ↦ .fractions (c i)) →
    Binary src (fun i ↦ Nearby.budget (m i) (K i)) →
    (∀ i, Full (X i).Q) →
    (∀ i (f : Fin (n i) → Fin (m i)), |((X i).Q.submatrix f id).det| ≤ 3) →
    (∀ i, (X i).Coordinates (v i) (B i) (D i) (z i) (p i)) →
    (∀ i, ChartTest (B i) (v i) (z i) (p i) (H i)) →
    (∀ i, (X i).Feasible (u i)) →
    (∀ i, liftQ (s i) = (X i).slack (u i)) →
    (∀ i, liftQ (x i).val = realMat (Pad.matrix (D i)) *ᵥ coordinatesOf (B i) (v i) (u i)) →
    (∀ i r, Circuits.Circuit (columns (D i)) (D i *ᵥ r) → |H i ⬝ᵥ r| ≤ 3) →
    (∀ i, 0 ≤ liftQ (c i).val ∘ (Subtype.val : (X i).Tight (v i) → Fin (m i))) →
    (∀ i r, PositionRay (D i) r → ¬ p i ∣ H i ⬝ᵥ r →
      1 ≤ (liftQ (c i).val ∘ Subtype.val) ⬝ᵥ realVec (D i *ᵥ r)) →
    (∀ i, 1170 * ((liftQ (c i).val ∘ Subtype.val) ⬝ᵥ
      (realMat (D i) *ᵥ coordinatesOf (B i) (v i) (u i))) ≤ (K i : ℝ)) →
    Procedure src (fun i ↦ Nearby.answer (X i) (w i) (t i) (u i))

def job {m n : ℕ} (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (s : Query m)
    (v : Point n) (B : Mat ℤ n n) (D : Matrix (X.Tight v) (Fin n) ℤ)
    (_z H : Vec ℤ n) (u : Point n) (x : Fractions m) (T : ℕ)
    (hx : liftQ x.val = realMat (Pad.matrix D) *ᵥ coordinatesOf B v u) (hp : 0 < m) :
    PriceJob where
  m := m
  n := n
  D := Pad.matrix D
  γ := H
  x := x
  T := T
  aux := Nearby.payload X w t s
  z := coordinatesOf B v u
  accept := Nearby.answer X w t u
  pos := hp
  position := hx

def Fallback : Prop :=
  ∀ {Ω : Type} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {v u : ∀ i, Point (n i)}
    {B : ∀ i, Mat ℤ (n i) (n i)} {D : ∀ i, Matrix ((X i).Tight (v i)) (Fin (n i)) ℤ}
    {t : Ω → ℤ} {w z H : ∀ i, Vec ℤ (n i)} {s : ∀ i, Query (m i)} {x : ∀ i, Fractions (m i)}
    {T : Ω → ℕ},
    (∀ i, Full (X i).Q) →
    (∀ i (f : Fin (n i) → Fin (m i)), |((X i).Q.submatrix f id).det| ≤ 3) →
    (∀ i, (X i).Coordinates (v i) (B i) (D i) (z i) 3) →
    (∀ i, ChartTest (B i) (v i) (z i) 3 (H i)) →
    (∀ i, (X i).Feasible (u i)) →
    (∀ i, liftQ (s i) = (X i).slack (u i)) →
    ∀ (hx : ∀ i, liftQ (x i).val = realMat (Pad.matrix (D i)) *ᵥ coordinatesOf (B i) (v i) (u i)),
    (∀ i r, Circuits.Circuit (columns (D i)) (D i *ᵥ r) → |H i ⬝ᵥ r| ≤ 3) →
    ∀ (hp : ∀ i, 0 < m i),
    (∀ i, MassRows (Pad.matrix (D i)) ((X i).slabs (v i) (B i)) (H i)) →
    PriceJob.Fallback (fun i ↦ job (X i) (w i) (t i) (s i) (v i) (B i) (D i)
      (z i) (H i) (u i) (x i) (T i) (hx i) (hp i))

end GroupOptimization.TrimodularIP.FallbackCode
