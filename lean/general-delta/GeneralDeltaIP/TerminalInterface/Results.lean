import GeneralDeltaIP.TerminalInterface.Project
import GeneralDeltaIP.TerminalSee.Results
import GeneralDeltaIP.TerminalFour.Results
import GeneralDeltaIP.TerminalRestrict.Results

/-! # Reusing the four active terminals as a new public clique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}

theorem makeInterface : MakeInterface := by
  intro K _ _ _ M _ X B u rk st out inj ev tr
  have see := seePairs X B u rk st out inj ev tr
  have imrk : finrank (ZMod 2) (B.map u) = 3 := by
    have mono : Injective (u.domRestrict B) :=
      fun x y eq ↦ Subtype.ext (inj x.property y.property eq)
    have dim := LinearMap.finrank_range_of_inj mono
    rwa [LinearMap.range_domRestrict,rk] at dim
  have all (a) (ha : a ∈ liveBits (B.map u)) (b) (hb : b ∈ liveBits (B.map u)) :
      pair a b ∈ B.map u := by
    by_cases eq : a = b
    · rw [eq,self_pair]
      exact Submodule.zero_mem _
    obtain ⟨z,hz,_,h⟩ := see a ha b hb eq
    exact ⟨z,hz,h⟩
  obtain ⟨size,full⟩ := fourActive _ ev imrk all
  obtain ⟨pub,small,same⟩ := restrictPublic X B u inj tr size full
  let D := liveBits (B.map u)
  have card : Fintype.card D = 4 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact size
  refine ⟨↥D,inferInstance,_,card,pub,small,st,?_⟩
  intro x hx simple
  by_cases zero : u x = 0
  · have eq : x = 0 := inj hx B.zero_mem (zero.trans (map_zero u).symm)
    exact ⟨∅,Set.empty_subset _,by simp [eq,lin]⟩
  obtain ⟨a,b,eq⟩ := ((same x hx).mp simple).resolve_left zero
  have ne : a ≠ b := by rintro rfl; exact zero (eq.trans (self_pair a))
  have hit : support (u x) = {a,b} := by rw [eq,support_pair ne]
  have active (i) (hi : i ∈ ({a,b} : Set M)) : i ∈ liveBits (B.map u) :=
    ⟨u x,⟨x,hx,rfl⟩,show i ∈ support (u x) by rwa [hit]⟩
  obtain ⟨z,hz,line,read⟩ := see a (active _ (by simp)) b (active _ (by simp)) ne
  exact (show z = x from inj hz hx (read.trans eq.symm)) ▸ line

theorem cutInterface : CutInterface := by
  intro K _ _ _ M _ S X Y Q B t pub tr st cut
  obtain ⟨u,inj,ev,tu,small,_⟩ := projectCut S X Y Q B t pub tr st cut
  exact makeInterface X B u cut.rank small cut.outside inj ev tu

end GroupOptimization.GeneralDeltaIP.Terminal
