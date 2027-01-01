import GeneralDeltaIP.Paper3.KpThin
import GeneralDeltaIP.Paper3.KpOfferResults
import GeneralDeltaIP.CliqueBalanced.Assembly

/-! # First gain quotient and clearing the original cells -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed

theorem first_region (k j : ℕ) :
    ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
    ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (U V A R : Space E) (e : Edge n → E) (P : Set E) (t : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin j)),
      N ≤ n → nonregularity U ≤ k → Specified V e P →
      SplitDisplay V (Set.range e) l t A R f g → U ⊔ R = V → distance U V ≤ j →
      ∃ (U' V' : Space E) (g' : Bits E →ₗ[ZMod 2] Bits (Fin j))
        (Y : Set M) (B : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (p : M → M) (v : Fin s → M),
        Y.ncard ≤ z ∧ distance U U' ≤ cliqueBound k ∧ U' ⊔ R = V' ∧ distance U' V' ≤ j ∧
        Region A P t f (e ∘ onEdges a) p v Y B ∧
        SplitDisplay V' (Set.range e) l t A R f g' ∧ Cleared A t f g' (publicPart B) := by
  obtain ⟨z,pick⟩ := Gain.chooseRegion j (modelSize j)
  refine ⟨z,?_⟩
  intro l s hs
  obtain ⟨m,hm,run⟩ := pick s hs
  obtain ⟨N,thin⟩ := markedSurvival m l j
  refine ⟨N,?_⟩
  intro E M _ _ n U V A R e P t f g large flag spec disp join near
  obtain ⟨a,visible,distinct⟩ := thin n large V R e P t spec disp.le disp.dist disp.marked
  obtain ⟨p,r,model⟩ := pinModel A R P t f m _ (hs.trans hm) disp.visible disp.cells visible distinct
  let _ : Nonempty E := ⟨e (onEdges a ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩)⟩
  let T := boundary A t f
  obtain ⟨proj,ker⟩ := projections j
  choose V' le displays cost using fun Γ ↦ project_display disp (proj Γ)
  choose σ F sys using fun Γ ↦ scalarSystems (V' Γ) A R _ t f _ (displays Γ)
  obtain ⟨good,supply,release⟩ := first_supply disp proj ker σ F sys
  obtain ⟨L,full,align⟩ := classBranches A P t f _ p r model disp.boundary_small
  have dv := disp.extra.trans (congrArg (· ⊓ LinearMap.ker g) disp.visible)
  obtain ⟨Γ,Y,B,b,rank,_,size,sub,cl,bal,safe,cut⟩ := run (cliqueBound k)
    T Set.univ good proj _ L disp.boundary_small (fun _ ↦ Set.subset_univ _) supply full
    (exclude flag disp.boundary_small dv disp.visible join near release)
  have away (i : Fin s) (x : M) (eq : p x = p (r (b i))) : x ∉ Y :=
    fun hit ↦ safe i ((align _ _).mpr eq) ⟨x,hit,rfl⟩
  have ordinary (i : Fin s) (x : M) :
      Sum.inl x ∈ L (b i) ∩ B ↔ x ∈ publicPart B ∧ p x = p (r (b i)) :=
    and_comm.trans (and_congr_right fun _ ↦ align _ _)
  obtain ⟨v,reg⟩ := region_of_model (model.reselect b (r ∘ b) (fun _ ↦ rfl))
    disp.boundary_small hs sub cl away cut (fun _ ↦ Set.inter_subset_right) ordinary
  obtain ⟨d,split,clear⟩ := clearRegion _ A R _ t f _ Y B (σ Γ) (F Γ)
    (displays Γ) sub cl (sys Γ) bal
  obtain ⟨join',near',price⟩ := restrict_join join near (le Γ) (displays Γ).le
  refine ⟨_,_,_,Y,B,b.trans a,p,v,size,price.trans ((cost Γ).trans ?_),join',near',reg,split,clear⟩
  rwa [ker]

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
