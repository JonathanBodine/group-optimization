import GeneralDeltaChallenges.WallRegionSupports

/-! # Separating the central marks from every peripheral mark -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe Block

variable {a m t : ℕ} {P : Panel a m t} {F V I J E : Type}
    {T : Relations.Rel F V} {q : F → F}

variable {M : Type} {L : Space P.Labels} {z : P.Labels → P.Labels}
    {s : M → P.Labels} {f : Bits P.Labels →ₗ[ZMod 2] Bits M}

def Separates (V : Space M) (A B J : Set M) :=
  ∃ I O, Disjoint I O ∧ I ∪ O = Bᶜ ∧ A ⊆ I ∧ J ⊆ O ∧ Splits V I O

structure Bands [Fintype M] (V : Space M) (J : Set M) (n w : ℕ) where
  disk : Set M
  belt : Fin n → Set M
  live : Live V
  whole : Together V Set.univ Set.univ
  wide : w < branchWidth (project V disk)
  joins : Together V disk disk
  clear : Disjoint disk J
  linked : ∀ i, Together V (belt i) (belt i)
  split : ∀ i, Separates V disk (belt i) J
  apart : ∀ i, Apart V disk (belt i)
  paired : ∀ i j, i ≠ j → Apart V (belt i) (belt j)

def EveryPiece : Prop :=
  ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
    (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
    Brick.Model P.R L P.lengths P.steps z s f → 4*(a+m+10) ≤ t →
      Set.range z = Set.range s

def Remote : Prop :=
  ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
    (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
    (c : Site P.r) (u : ℕ) (X Y : Set P.Labels),
    Brick.Model P.R L P.lengths P.steps z s f → P.central c →
    start a m ≤ u → 8*u ≤ t →
    (∀ v ∈ P.sites (z ⁻¹' X), far u c v) → (∀ v ∈ P.sites (z ⁻¹' Y), ¬ far (8*u) c v) →
      Apart (L.map f) (s ⁻¹' X) (s ⁻¹' Y) ∧ Splits (L.map f) (s ⁻¹' X) (s ⁻¹' Y)

def Barrier : Prop :=
  ∀ a m t (P : Panel a m t) {M : Type} [Fintype M] (L : Space P.Labels)
    (z : P.Labels → P.Labels) (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M)
    (c : Site P.r) (u : ℕ) (X Y : Set P.Labels),
    Brick.Model P.R L P.lengths P.steps z s f → P.central c →
    80*start a m + 2*reach a m ≤ u → 129*u ≤ t →
    P.sites (z ⁻¹' X) ⊆ ball c (u/2) →
    P.encloses z Y (ring c (2*u) (96*u)) (ring c u (128*u)) →
    P.sites (z ⁻¹' Y) ⊆ ring c (u/2) (129*u) →
      Separates (L.map f) (s ⁻¹' X) (s ⁻¹' Y) (P.peripheral z s)

def Surround : Prop :=
  ∀ a m b n w : ℕ, ∃ t₀, ∀ t, t₀ ≤ t → ∀ (P : Panel a m t)
    {M : Type} [Fintype M] (L : Space P.Labels) (z : P.Labels → P.Labels)
    (s : M → P.Labels) (f : Bits P.Labels →ₗ[ZMod 2] Bits M),
    Brick.Model P.R L P.lengths P.steps z s f → P.broad z s L (L.map f) b →
      Nonempty (Bands (L.map f) (P.peripheral z s) n w)

end GroupOptimization.GeneralDeltaIP.WallRegion
