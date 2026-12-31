import GeneralDeltaChallenges.RationalWallInput

/-! # All three localization conclusions for a common display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

def Located [Fintype F] (D : Link r → ℕ) (U : Relations.Rel F (Steps D)) (a b c : ℕ) :=
  ∃ (H : Type) (_ : Fintype H) (T : Relations.Rel F (Mark D)) (q : F → H)
    (B : Set (Site r)) (o : Site r) (k x y n : ℕ),
    k ≤ a ∧ B.ncard ≤ a ∧ distance U (wallSpace D T) ≤ b ∧ r ≤ c*n ∧
    Good D T q B o k x y n ∧ Both (wallSpace D T) (region D T q (square r x y n))

def sizeBound (k d b h : ℕ) :=
  PortCut.scale k (joint k h) * (2 * Patchwork.units k (2 * (2*d + 2*(b+(joint k h+1))) + 1))

def Localize : Prop :=
  ∀ {F : Type} [Fintype F] (r k d b h : ℕ) (D : Link r → ℕ)
    (L : Submodule ℚ (F ⊕ Steps D → ℚ)),
    10 ≤ r → sizeBound k d b h ≤ r → rho L ≤ d → Perimeter.Near D (modTwo L) k b →
    (∀ T, Faithful T → EvenMarks T → distance (modTwo L) (wallSpace D T) ≤ b → PathTest D T h) →
      Located D (modTwo L) (k+1) (b+(joint k h+1)) (sizeBound k d b h)

def ByLength : Prop :=
  ∀ {F : Type} (r h : ℕ) (D : Link r → ℕ) (T : Relations.Rel F (Mark D)),
    (∀ e, D e ≤ h) → PathTest D T h

def Family (ok : ∀ r, (Link r → ℕ) → Prop) (d p : ℕ) :=
  ∃ a b c r₀ : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 10 ≤ r₀ ∧
    ∀ r, r₀ ≤ r → ∀ D, ok r D → ∀ {F : Type} [Fintype F]
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)), Input d p D L → Located D (modTwo L) a b c

def Uniform : Prop :=
  ∀ (ok : ∀ r, (Link r → ℕ) → Prop) (d p : ℕ),
    (∀ b, ∃ h, ∀ r, 10 ≤ r → ∀ D, ok r D → ∀ {F : Type} [Fintype F]
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (T : Relations.Rel F (Mark D)),
      Input d p D L → Faithful T → EvenMarks T →
      distance (modTwo L) (wallSpace D T) ≤ b → PathTest D T h) → Family ok d p

def BoundedLengths : Prop :=
  ∀ d p h : ℕ, Family (fun _ D ↦ ∀ e, D e ≤ h) d p

def Localization : Prop :=
  ∀ d p, 2 ≤ d → 5 ≤ p → Family (fun _ _ ↦ True) d p

def FromShort : Prop := Short → Localization

end GroupOptimization.GeneralDeltaIP.RationalWall
