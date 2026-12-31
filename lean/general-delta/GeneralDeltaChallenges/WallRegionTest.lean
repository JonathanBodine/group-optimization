import GeneralDeltaChallenges.WallRegionWords

/-! # Tests supported on separated physical factors of a small shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.blocked (P : Panel a m t) (S : Set P.Labels) :=
  P.p '' exceptions (P.groups S)

def Panel.points (P : Panel a m t) (S : Set P.Labels) : Set (Site P.r) :=
  {u | ∃ i ∈ P.physical S, ∃ v, v ≠ .inl P.o ∧ P.own v = u ∧ meets P.T P.q (P.q i) v}

def Panel.clear (P : Panel a m t) (S : Set P.Labels) :=
  {u ∈ P.points S | ∀ w ∈ P.blocked S, ¬ far a u w}

def Panel.zeroAt (P : Panel a m t) (S : Set P.Labels) (b : Site (12*t)) :=
  (restrictCoords (ZMod 2) (roots P.lengths (P.groups S) b)).comp P.potential

def Panel.test (P : Panel a m t) (S : Set P.Labels) (z : Bits (P.F ⊕ Mark P.D)) :
    Bits P.Labels →ₗ[ZMod 2] ZMod 2 where
  toFun x := phys P.F (Mark P.D) z ⬝ᵥ P.coordinates (S.indicator x)
  map_add' x y := by
    have eq : S.indicator (x+y) = S.indicator x + S.indicator y := Set.indicator_add S x y
    rw [eq,map_add,dotProduct_add]
  map_smul' c x := by
    have eq : S.indicator (c • x) = c • S.indicator x := by
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    rw [eq,map_smul,dotProduct_smul,RingHom.id_apply]

def IsZero : Prop :=
  ∀ a m t (P : Panel a m t) (S : Set P.Labels) (b : Site (12*t))
    (i : P.F) (v : Mark P.D) (z : Bits (P.F ⊕ Mark P.D)),
    i ∈ P.physical S → v ≠ .inl P.o → meets P.T P.q (P.q i) v →
    P.own v ∈ P.clear S → z ∈ P.T → Local P.q (P.q i) z →
    ∀ x ∈ P.solutions, (∀ e ∉ S, P.output x e = 0) → P.zeroAt S b x = 0 →
      P.test S z (P.output x) = 0

def Independent : Prop :=
  ∀ {J : Type} [Fintype J] (a m t : ℕ) (P : Panel a m t) (S : Set P.Labels)
    (i : J → P.F) (v : J → Mark P.D), (∀ j, i j ∈ P.physical S) →
    (∀ j, v j ≠ .inl P.o) → (∀ j, meets P.T P.q (P.q (i j)) (v j)) →
    (∀ j k, j ≠ k → ¬ far a (P.own (v j)) (P.own (v k))) →
    ∃ z : J → Bits (P.F ⊕ Mark P.D), (∀ j, z j ∈ P.T ∧ Local P.q (P.q (i j)) (z j)) ∧
      P.R.map (LinearMap.pi fun j ↦ P.test S (z j)) = ⊤

def Few : Prop :=
  ∀ a m t (P : Panel a m t) (S : Set P.Labels) (A : Set (Site P.r)),
    A ⊆ P.clear S → (∀ u ∈ A, ∀ w ∈ A, u ≠ w → ¬ far a u w) →
      A.ncard ≤ cutOrder P.R S + (2*(P.groups S).ncard+1)

end GroupOptimization.GeneralDeltaIP.WallRegion
