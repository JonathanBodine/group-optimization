import GeneralDeltaIP.Paper3.KpMarks
import GeneralDeltaIP.FlagLaws.Results

/-! # A physical terminal minor from localized quotient equations -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed Routing
variable {m n b d s : ℕ} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I₀ P : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

theorem nearby_flag {A : Space E} (flag : nonregularity U ≤ k) (near : distance U A ≤ d) :
    nonregularity A ≤ k + 2*d := by
  apply (Flag.lipschitz A U).trans
  refine Nat.add_le_add flag ((codimSum_le_twice_distance A U).trans ?_)
  rw [distance_comm]
  exact Nat.mul_le_mul_left 2 near

def encloseSize (d m b : ℕ) := 8*markerBound d+20*d+m+5 + limit (2*b) + markerBound d + 6

/-- The stars and the surviving edge labels still belong to the folded
presentation. Only the original problem and the terminal minor carry the
quotient equations. -/
theorem low_minor {N p ℓ : ℕ} {W : Space E} {q₀ : Edge N → E}
    {ι : Fin n ↪o Fin N} {π : M → M} {r : Fin n → M} {L : Fin n → Set (M ⊕ E)}
    (model : Folded W X t f g R Y P (q₀ ∘ onEdges ι) π r L)
    (A : Set (Bits E)) (Z : Set M)
    (incl : Z ⊆ R) (sub : ∀ w ∈ A, locations X t f R w ⊆ Z)
    (initial : Low (stars (sees X t f R)) L (Sum.inl '' Z) d)
    (pos : 0 < d) (size : Fintype.card (Hub Y k) ≤ d)
    (big : encloseSize d m b ≤ n) (many : 5 ≤ m)
    (budget : 2^cliqueBound s*3+finrank (ZMod 2) (Submodule.span (ZMod 2) A) < m)
    (flag : nonregularity U ≤ p) (spend : p+2*ℓ ≤ s)
    (close : distance U (W ⊓ dual (Submodule.span (ZMod 2) A)) ≤ ℓ) :
    TerminalMinor U q₀ b s ℓ := by
  unfold encloseSize at big
  obtain ⟨D,I,S,F,j₀,r₀,L₀,has,closed,few,lay⟩ := arrange_with d m many L Z size
    (by omega) model.visible model.full incl initial pos
  have loc := loc_span model.visible lay.inside closed A (fun w hw ↦ (sub w hw).trans has)
  obtain ⟨P',q',pot,retain⟩ := Physical.realize model.visible lay many model.duality
    modelWires setPrices releasePoles
  obtain ⟨a,c,B,seam,pot',rank⟩ := make_local model.visible lay (by omega)
    model.duality pot retain loc
  refine ⟨Poles S F m,M,inferInstance,inferInstance,_,_,X,t,I,a,c,B,q',close,
    (center_flag _ _).trans ((nearby_flag flag close).trans spend),model.visible.pieces.1,
    seam,pot',by omega,?_⟩
  exact parentRanks W X t f g R Y P q₀ ι π r L D I S F j₀ r₀ L₀ model lay few
    (by omega)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
