import GeneralDeltaChallenges.PortCutSquares

/-! # Locality outside a single remote branch vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

def remote (o : Site r) := col o = 2 ∧ row o = 1 ∧ o ∉ window r

/-- Only the branch coordinate of the remote site is excluded.
The internal coordinates that it owns are still tested. -/
def used (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (j : H) (o P : Site r) :=
  ∃ v : Mark D, v ≠ .inl o ∧ owner D v = P ∧ meets T q j v

def Patch (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (X : Set (Site r)) (o : Site r) (k : ℕ) :=
  ∀ j, (∃ P ∈ X, Active D T q j P) →
    ∀ P Q, used D T q j o P → used D T q j o Q → far k P Q

def Preserve : Prop :=
  ∀ {F H : Type} (r k : ℕ) (D : Link r → ℕ) (T T' : Relations.Rel F (Mark D))
    (q : F → H) (t : F → H × Bool) (B X : Set (Site r)) (o : Site r),
    LocalParts D T q B k → remote o → X ⊆ window r → Disjoint X B →
    Keeps T T' q t (.inl o) → Separates T' t (owner D) X (owner D ⁻¹' B) (.inl o) →
      LocalParts D T' t (insert o B) k ∧ Patch D T' t X o k

def Good (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (B : Set (Site r)) (o : Site r) (k x y n : ℕ) :=
  Faithful T ∧ EvenMarks T ∧ LocalParts D T q B k ∧ remote o ∧
  1 ≤ n ∧ room r x y n ∧ square r x y n ⊆ window r ∧
    Disjoint (square r x y n) B ∧ Patch D T q (square r x y n) o k

def Second : Prop :=
  ∀ {F H : Type} [Fintype F] (r k b h : ℕ) (D : Link r → ℕ)
    (U : Relations.Rel F (Steps D)) (T : Relations.Rel F (Mark D))
    (q : F → H) (B : Set (Site r)),
    10 ≤ r → scale k (joint k h) ≤ r →
    Faithful T → B.ncard ≤ k → distance U (wallSpace D T) ≤ b →
    LocalParts D T q B k → PathTest D T h →
      ∃ (T' : Relations.Rel F (Mark D)) (t : F → H × Bool) (o : Site r) (x y n : ℕ),
        r ≤ scale k (joint k h) * n ∧ distance U (wallSpace D T') ≤ b + (joint k h + 1) ∧
        (insert o B).ncard ≤ k + 1 ∧ Good D T' t (insert o B) o k x y n

end GroupOptimization.GeneralDeltaIP.PortCut
