import GeneralDeltaChallenges.WallRegionTest
import GeneralDeltaIP.WallRegionWords.Results
import GeneralDeltaIP.WallRegionLocal.Results
import GeneralDeltaIP.WallRegionRoots.Results
import GeneralDeltaIP.WallRegionShared.Results

/-! # Vanishing tests on a physical factor away from blocked sites -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Binary Relations PotentialTable TableRegion Subdivision Tracks Wall
open scoped Classical

variable {a m t : ℕ} {P : Panel a m t} {S : Set P.Labels}
    {i : P.F} {x z : Bits (P.F ⊕ Mark P.D)}

/-- On a used factor every physical coordinate of the panel is retained,
so masking to the support of the output preserves the pairing. -/
private theorem test_eq (used : P.q i ∈ P.partsUsed) (loc : Local P.q (P.q i) z)
    (off : ∀ e ∉ S, P.output x e = 0) :
    P.test S z (P.output x) = phys P.F (Mark P.D) z ⬝ᵥ phys P.F (Mark P.D) x := by
  change phys P.F (Mark P.D) z ⬝ᵥ P.coordinates (S.indicator (P.output x)) = _
  rw [physicalValues]
  apply Finset.sum_congr rfl
  intro e _
  by_cases eq : P.q e = P.q i
  · by_cases he : e ∈ P.physical S
    · rw [Set.indicator_of_mem he]
    have mem : Sum.inl e ∈ P.labels :=
      .inl ⟨e,show P.q e ∈ P.partsUsed by rw [eq]; exact used,rfl⟩
    have zero : phys P.F (Mark P.D) x e = 0 :=
      off ⟨.inl e,mem⟩ (fun hit ↦ he ⟨_,hit,rfl⟩)
    rw [Set.indicator_of_notMem he,zero]
  rw [show phys P.F (Mark P.D) z e = 0 from loc e eq,zero_mul,zero_mul]

private theorem potential_zero {b : Site (12*t)}
    (off : ∀ e ∉ S, P.output x e = 0) (zero : P.zeroAt S b x = 0) :
    ∀ w, owner P.lengths w ∉ exceptions (P.groups S) → P.potential x w = 0 := by
  have high := P.high
  apply vanish (12*t) (by omega) P.lengths (P.groups S) b
  · intro v hv
    exact congrFun zero ⟨v,hv⟩
  intro e he
  refine (congrFun (stepValues a m t P x).symm e).trans (off _ ?_)
  exact fun hit ↦ he ⟨P.steps e,⟨e,rfl,rfl⟩,hit⟩

theorem isZero : IsZero := by
  intro a m t P S b i v z hi ne hit clear hz loc x hx off zero
  have used := physical_used hi
  have sol : Sum.elim (phys P.F (Mark P.D) x) (marks P.F (Mark P.D) x) ∈ dual P.T := by
    rw [show Sum.elim (phys P.F (Mark P.D) x) (marks P.F (Mark P.D) x) = x by
      ext (i|w) <;> rfl]
    exact hx.1
  rw [test_eq used loc off,elim_dual.mp sol z hz]
  apply Finset.sum_eq_zero
  intro w _
  change z (.inr w) * x (.inr w) = 0
  by_cases nz : z (.inr w) = 0
  · rw [nz,zero_mul]
  apply mul_eq_zero_of_right
  by_cases ground : w = .inl P.o
  · subst w
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨_,rfl⟩
  have seen : meets P.T P.q (P.q i) w := ⟨z,hz,loc,nz⟩
  have here := locality a m t P (P.q i) used
  have near := (here v ne hit).2 w ground seen
  obtain ⟨u,rfl⟩ := (here w ground seen).1
  exact potential_zero off zero u fun bad ↦
    clear.2 _ ⟨_,bad,(P.shift.owner_node P.D u).symm⟩ near

end GroupOptimization.GeneralDeltaIP.WallRegion
