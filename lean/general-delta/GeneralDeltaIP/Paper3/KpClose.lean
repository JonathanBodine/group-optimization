import GeneralDeltaIP.Paper3.KpPaste
import GeneralDeltaIP.Paper3.Uniform
import GeneralDeltaIP.CliqueParentsRank.Results
import GeneralDeltaIP.CliqueParents.Results
import GeneralDeltaIP.TerminalResult.Core

/-! # Refining the two-sided repair and bounding the number of specified labels -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

variable {n b : ℕ} {q₀ : Edge n → E} {P : Set E}

theorem assemble (spec : Specified U q₀ P) {W A : Space E} {t : E → C}
    {f : Bits E →ₗ[ZMod 2] Bits M}
    (cost : distance U W ≤ b) (ker : dual W = A ⊓ LinearMap.ker f)
    (four : 4 ≤ Fintype.card M) (ind : Independent A t) (map : Pair.Mapping A f)
    (other : ∀ c, 2*b+2 < edgeRank (q₀ ⁻¹' (t ⁻¹' {c}))ᶜ) :
    NearTriangle U (Set.range q₀) b (limit (2*b)) := by
  obtain ⟨J,V,ij,iv,r,D,g,refine',eq,cells⟩ := Clique.triangle t A f four ind map
  have tri : TriangleDisplay W r := ⟨V,iv,D,g,cells,ker.trans eq⟩
  refine ⟨J,ij,r,W,tri,cost,?_⟩
  intro j
  rw [Nat.card_coe_set_eq]
  rcases (r ⁻¹' {j}).eq_empty_or_nonempty with empty | ⟨a,ha⟩
  · rw [empty,Set.inter_empty,Set.ncard_empty]
    exact Nat.zero_le _
  have sub : (q₀ ⁻¹' (t ⁻¹' {t a}))ᶜ ⊆ (q₀ ⁻¹' (r ⁻¹' {j}))ᶜ := by
    intro i hi h
    exact hi (refine' _ _ ((show r (q₀ i) = j from h).trans (show r a = j from ha).symm))
  exact limitEdges U n q₀ P spec _ (2*b)
    (by rw [Nat.add_comm]; exact Pair.cutOrder_le_of_dual_distance cost _ (tri.order j))
    ((other _).trans_le (Mark.Linking.mono (gradient n) sub))

/-- Data required of the large outside region before independent sampling. -/
def TerminalMinor (U : Space E) (q₀ : Edge n → E) (b s d : ℕ) :=
  ∃ (T V : Type) (_ : Fintype T) (_ : Fintype V) (N L X : Space E)
    (t : E → E) (I : Set E) (a c : Bits E → T ⊕ V)
    (B : Relations.Rel E T) (q : Arc T → E),
    distance U N ≤ d ∧ nonregularity L ≤ s ∧ Independent X t ∧
    Seam N (t ⁻¹' I) (center X (t ⁻¹' I)) a c B ∧ Potentials L B q ∧
    2^cliqueBound s * 3 < finrank (ZMod 2) (B.map (marks E T)) ∧
    ∀ z, 2*b+2 < edgeRank (q₀ ⁻¹' (combined t I ⁻¹' {z}))ᶜ

theorem finish {s d : ℕ} (spec : Specified U q₀ P)
    (minor : TerminalMinor U q₀ b s d) (repair : Paste s h)
    (budget : d + (2*h+7*cliqueBound s) ≤ b) :
    NearTriangle U (Set.range q₀) b (limit (2*b)) := by
  obtain ⟨T,V,it,iv,N,L,X,t,I,a,c,B,q,close,flag,ind,seam,pot,many,other⟩ := minor
  obtain ⟨M,im,Z,W,f,four,dist,ker,map⟩ :=
    repair N L (t ⁻¹' I) (center X (t ⁻¹' I)) a c B q seam pot flag many
  exact assemble spec ((distance_triangle U N W).trans ((Nat.add_le_add close dist).trans budget))
    ker four (pastingIndependent X Z t I ind) map other

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
