import GeneralDeltaChallenges.ExchangeWindow
import GeneralDeltaIP.ExchangeLabels.Results
import GeneralDeltaIP.TrackMobile.Results
import GeneralDeltaIP.DetourSub.Results
import GeneralDeltaIP.DetourWall.Results

/-! # Moving marks away from one link and balancing subdivided walls -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Tracks Wall Perimeter Relations Subdivision Detour Switch Finset
open scoped Classical

variable {r h : ℕ} {D : Link r → ℕ}

private theorem room {A : Set (Tracks.Mark D)} (win : ∀ v ∈ A, owner D v ∈ window r)
    (apart : Apart (owner D) (far (radius h)) A) (many : 1 < A.ncard) :
    4 * guarding h 0 ≤ r := by
  by_contra small
  apply many.not_ge
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro u hu v hv
  apply apart u hu v hv
  have one := win u hu
  have two := win v hv
  simp only [window,Set.mem_ofPred_eq,far,within,radius,close] at one two ⊢
  omega

theorem reposition : Reposition := by
  intro r h D l A pos apart many
  have size := room (fun v hv ↦ (pos v hv).1) apart many
  let S := nodes (Site r) D l ⁻¹' A
  have bij := (labels (V := Site r) D l).1
  have deep (v) (hv : v ∈ S) : inside (owner (shorten D l) v) (guarding h 0) := by
    rw [← owners r D l v]
    have win := (pos _ hv).1
    simp only [window,Set.mem_ofPred_eq,close,inside] at win ⊢
    omega
  have sep : Apart (owner (shorten D l)) (far (guarding h 0)) S := by
    intro u hu v hv near
    rw [← owners r D l u,← owners r D l v] at near
    have eq : nodes (Site r) D l u = nodes (Site r) D l v :=
      apart _ hu _ hv (by unfold far within close radius; unfold far within close at near; omega)
    exact Sum.inl.inj (bij.1 (a₁ := .inl u) (a₂ := .inl v) eq)
  refine ⟨S,?_,fun hv ↦ (pos _ hv).2.1 rfl,fun hv ↦ (pos _ hv).2.2 rfl,?_⟩
  · apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
    intro x hx
    obtain ⟨v|i,rfl⟩ := bij.2 x
    · exact ⟨v,hx,rfl⟩
    exact ((pos _ hx).2.1 rfl).elim
  intro R J _ _ small x g inj sub
  obtain ⟨t,route⟩ := wallGuard r h 0 _ S (by omega) deep sep small x g inj sub
  refine ⟨t,fun b ↦ ?_⟩
  obtain ⟨t',star,_,hold,hit⟩ := route b
  exact ⟨t',star,hold,hit⟩

/-- A potential annihilated by every step difference is constant, first
along each subdivided link and then across the underlying wall. -/
private theorem wall_flat (l : Link r) (large : 10 ≤ r) (u : Bits (Tracks.Mark D))
    (zero : diff (ZMod 2) (source (lo r) D) (target (hi r) D) u = 0) :
    ∀ v, u v = u (.inl (lo r l)) := by
  have step (i : Link r) (j : Fin (D i+1)) :
      u (source (lo r) D ⟨i,j⟩) = u (target (hi r) D ⟨i,j⟩) :=
    (sub_eq_zero.mp (show u (target (hi r) D ⟨i,j⟩) - u (source (lo r) D ⟨i,j⟩) = 0
      from congrFun zero ⟨i,j⟩)).symm
  have path (i : Link r) (j : Fin (D i+1)) :
      u (.inl (lo r i)) = u (source (lo r) D ⟨i,j⟩) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using
        ih.trans (step i j.castSucc)
  have ends (i : Link r) (_ : i ≠ l) : u (.inl (lo r i)) = u (.inl (hi r i)) := by
    simpa only [target,Fin.lastCases_last] using (path i (Fin.last _)).trans (step i _)
  have sites := constant (lo r) (hi r) l (wallBypass r l large) (fun v ↦ u (.inl v)) ends
  rintro (v|⟨i,j⟩)
  · exact sites _ _
  exact (path i j.succ).symm.trans (sites _ _)

theorem wallBalance : WallBalance := by
  intro F r D l T large even x hx u zero
  have flat := wall_flat l large u zero
  change (∑ v, x (.inr v) * u v) = 0
  simp only [flat,← sum_mul,even x hx,zero_mul]

end GroupOptimization.GeneralDeltaIP.PathExchange
