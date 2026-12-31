import GeneralDeltaChallenges.PatchworkExterior
import GeneralDeltaChallenges.PatchworkSplit

/-! # A separated row of squares inside one localized patch -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

def touched (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (X : Set (Site r)) := {h | ∃ P ∈ X, Active D T q h P}

def region (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (X : Set (Site r)) : Set (F ⊕ Steps D) :=
  Sum.inl '' (q ⁻¹' touched D T q X) ∪ Sum.inr '' pathsAt D X

def Row (r k : ℕ) (X : Set (Site r)) (x : I → ℕ) (y n : ℕ) :=
  (∀ i, room r (x i) y n ∧ hood r (x i) y n k ⊆ X) ∧
    ∀ i j, ∀ P ∈ hood r (x i) y n k, ∀ Q ∈ hood r (x j) y n k,
      far (k+1) P Q → i = j

def units (k m : ℕ) := (m+1) * (4*k+20)

def Place : Prop :=
  ∀ (r k a b s m : ℕ), room r a b s → 2 * units k m ≤ s →
    ∃ (x : Fin m → ℕ) (y n : ℕ), 1 ≤ n ∧ s ≤ 2 * units k m * n ∧
      Row r k (square r a b s) x y n

def PathEnds : Prop :=
  ∀ (r k a b s : ℕ) (D : Link r → ℕ) (e : Steps D),
    owner D (source (lo r) D e) = lo r e.1 ∧
    far 1 (lo r e.1) (owner D (target (hi r) D e)) ∧
    (lo r e.1 ∈ square r a b s →
      owner D (source (lo r) D e) ∈ hood r a b s k ∧
      owner D (target (hi r) D e) ∈ hood r a b s k)

end GroupOptimization.GeneralDeltaIP.Patchwork
