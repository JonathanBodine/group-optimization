import GeneralDeltaChallenges.WallRegionTest

/-! # Sets of sites occupied by the labels of a panel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

def Panel.sites (P : Panel a m t) (S : Set P.Labels) : Set (Site P.r) :=
  P.points S ∪ P.blocked S ∪ P.p '' (hi (12*t) '' P.groups S)

def Panel.loc (P : Panel a m t) (e : P.Labels) := P.sites {e}

def Sites : Prop :=
  ∀ a m t (P : Panel a m t) (S : Set P.Labels), P.sites S = ⋃ e ∈ S, P.loc e

def Located : Prop :=
  ∀ a m t (P : Panel a m t), ∀ e, (P.loc e).Nonempty ∧ P.loc e ⊆ Set.range P.p ∧
    ∀ v ∈ P.loc e, ∀ w ∈ P.loc e, far (a+1) v w

def StepSites : Prop :=
  ∀ a m t (P : Panel a m t), ∀ e : Steps P.lengths,
    P.loc (P.steps e) = {P.p (lo _ e.1),P.p (hi _ e.1)}

def PhysicalSites : Prop :=
  ∀ a m t (P : Panel a m t) (e : P.Labels) (i : P.F),
    e.val = Sum.inl i →
    P.loc e = {u | ∃ v, v ≠ .inl P.o ∧ P.own v = u ∧ meets P.T P.q (P.q i) v}

def Net : Prop :=
  ∀ a m t (P : Panel a m t) (S : Set P.Labels), ∃ A : Set (Site P.r),
    A.ncard ≤ cutOrder P.R S + 4*(P.groups S).ncard+1 ∧
    ∀ u ∈ P.sites S, ∃ v ∈ A, far a u v

def Count : Prop :=
  ∀ a r (A S : Set (Site r)), (∀ u ∈ S, ∃ v ∈ A, far a u v) →
    S.ncard ≤ A.ncard * ((2*a+1)*(2*a+1))

def siteLimit (a : ℕ) := (2 + 4 * Brick.allowance 10 + 1) * ((2*a+1)*(2*a+1))

def Bounded : Prop :=
  ∀ a m t (P : Panel a m t) (S : Set P.Labels), cutOrder P.R S ≤ 2 →
    Brick.Small (Brick.strands P.steps) (Brick.allowance 10) S →
      (P.sites S).ncard ≤ siteLimit a

end GroupOptimization.GeneralDeltaIP.WallRegion
