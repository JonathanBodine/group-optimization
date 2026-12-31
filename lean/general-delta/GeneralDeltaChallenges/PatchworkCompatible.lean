import GeneralDeltaChallenges.PatchworkRow

/-! # Applying localization to separated neighborhoods -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

def Compatible : Prop :=
  ∀ {F H I : Type} (r k a b s : ℕ) (D : Link r → ℕ)
    (T : Relations.Rel F (Mark D)) (q : F → H) (B : Set (Site r)) (o : Site r)
    (x : I → ℕ) (y n : ℕ),
    Good D T q B o k a b s → Row r k (square r a b s) x y n →
    let N := fun i ↦ owner D ⁻¹' hood r (x i) y n k
    let M := fun i ↦ touched D T q (square r (x i) y n)
    let L := fun i ↦ pathsAt D (square r (x i) y n)
    Pairwise (fun i j ↦ Disjoint (N i) (N j)) ∧
    Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧
    Home T q (.inl o) N M ∧ Edges (source (lo r) D) (target (hi r) D) N L ∧
    Pairwise (fun i j ↦ Disjoint (labels q M L i) (labels q M L j))

def Smaller : Prop :=
  ∀ {F H : Type} (r k a b s : ℕ) (D : Link r → ℕ)
    (T : Relations.Rel F (Mark D)) (q : F → H) (B : Set (Site r)) (o : Site r)
    (x y n : ℕ),
    Good D T q B o k a b s → 1 ≤ n → room r x y n → hood r x y n k ⊆ square r a b s →
      Good D T q B o k x y n

def Third : Prop :=
  ∀ {F H : Type} [Fintype F] [Fintype H] (r k a b s m : ℕ) (D : Link r → ℕ)
    (T : Relations.Rel F (Mark D)) (q : F → H) (B : Set (Site r)) (o : Site r),
    10 ≤ r → 2 * units k m ≤ s → 2 * Flag.nonregularity (wallSpace D T) < m →
    Good D T q B o k a b s →
      ∃ x y n, s ≤ 2 * units k m * n ∧ Good D T q B o k x y n ∧
        Both (wallSpace D T) (region D T q (square r x y n))

end GroupOptimization.GeneralDeltaIP.Patchwork
