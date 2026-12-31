import GeneralDeltaIP.WallRegionBelt.Basic
import GeneralDeltaIP.WallRegionLocated.Results
import GeneralDeltaIP.WallRegionNet.Results
import GeneralDeltaIP.WallRegionPlace.Results
import GeneralDeltaIP.PathSum.Results

/-! # Constant potentials on the entire subdivided annulus -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Relations Subdivision Tracks Wall PortCut

variable {a m t u : ℕ} {P : Panel a m t} {c : Site P.r} {S T : Set P.Labels}

private theorem retained (deep : P.deep c (8*u)) {i : Link P.r}
    (low : lo P.r i ∈ ring c (2*u) (6*u)) : i ∈ Set.range P.l := by
  have pos : u ≠ 0 := by
    rintro rfl
    exact low.2 low.1
  have sub (v : Site P.r) (near : far (8*u) c v) : v ∈ Set.range P.p := by
    have hit := deep.2 v near
    have size := P.high
    simp only [Panel.interior,middleBox,square,Set.mem_ofPred_eq] at hit
    apply (fill _ _ _ _ P.p P.l P.shift).1 <;> omega
  have edge := (wallSteps P.r _ _).mp ⟨i,rfl,rfl⟩
  have near := low.1
  unfold far within close at near
  apply (fill _ _ _ _ P.p P.l P.shift).2
  · apply sub
    unfold far within close
    omega
  apply sub
  unfold far within close
  omega

private theorem absent (gap : P.gap c u S T) (e : Steps P.lengths)
    (low : lo P.r (P.l e.1) ∈ ring c (2*u) (6*u)) : P.steps e ∉ S ∪ T := by
  have loc : lo P.r (P.l e.1) ∈ P.loc (P.steps e) := by
    rw [stepSites,P.shift.left]
    exact Set.mem_insert ..
  have hit (A : Set P.Labels) (h : P.steps e ∈ A) : lo P.r (P.l e.1) ∈ P.sites A := by
    rw [sites]
    exact Set.mem_iUnion₂.mpr ⟨_,h,loc⟩
  rintro (h|h)
  · have near := gap.1 _ (hit S h)
    apply low.2
    unfold far within close at near ⊢
    omega
  have near := low.1
  apply gap.2 _ (hit T h)
  unfold far within close at near ⊢
  omega

theorem constant_of_belt (tie : Belt) : Constant := by
  intro a m t P c u S T size deep gap x hx
  let w := marks P.F (Tracks.Mark P.D) x
  have flat (i : Link P.r) (low : lo P.r i ∈ ring c (2*u) (6*u))
      (j : Fin (P.D i + 1)) :
      diff (ZMod 2) (source (lo P.r) P.D) (target (hi P.r) P.D) w ⟨i,j⟩ = 0 := by
    obtain ⟨k,rfl⟩ := retained deep low
    exact hx _ (absent gap ⟨k,j⟩ low)
  have ends (i : Link P.r) (low : lo P.r i ∈ ring c (2*u) (6*u)) :
      w (.inl (lo P.r i)) = w (.inl (hi P.r i)) := by
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [← pathSum (lo P.r) (hi P.r) P.D w i]
    exact Finset.sum_eq_zero fun j _ ↦ flat i low j
  obtain ⟨b,same⟩ := tie P.r u c (by omega) deep.1 (w ∘ Sum.inl) (fun i low _ ↦ ends i low)
  refine ⟨b,fun v near ↦ ?_⟩
  have wide : P.own v ∈ ring c (2*u) (6*u) := by
    simp only [ring,Set.mem_ofPred_eq,far,within,close] at near ⊢
    omega
  rcases v with v|⟨i,j⟩
  · exact same v wide
  have follow (k : Fin (P.D i + 1)) : w (source (lo P.r) P.D ⟨i,k⟩) = b := by
    induction k using Fin.induction with
    | zero => exact same _ wide
    | succ k ih =>
      have eq : w (target (hi P.r) P.D ⟨i,k.castSucc⟩) =
          w (source (lo P.r) P.D ⟨i,k.castSucc⟩) := sub_eq_zero.mp (flat i wide k.castSucc)
      simpa only [source,target,Fin.lastCases_castSucc,Fin.cases_succ] using eq.trans ih
  exact follow j.succ

end GroupOptimization.GeneralDeltaIP.WallRegion
