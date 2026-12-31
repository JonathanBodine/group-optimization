import GeneralDeltaChallenges.PartnersRule
import GeneralDeltaIP.RolesSides.Results

/-! # Retaining reciprocal proposals on moving sites -/

namespace GroupOptimization.GeneralDeltaIP.Partners

open Filter Roles Signal

theorem exactPartner : Exact := by
  intro h k f given X A P obs loc i j b next
  obtain ⟨u,step,hit⟩ := given obs loc i b
  have eq := (nearest obs b i j next).2 u step
  have close := equivalences.2.2.1 j u eq
  have bit : face P j b = face P u b := by
    simp only [face, (nearFacts obs j u close).2.2.1]
  filter_upwards [hit,eq] with x proposal sameSite
  rw [proposal, sameSite, bit]

theorem repairOf (finish : Completion) : Repair := by
  intro h k f given
  have even (F : Frame h k) : Even (Fintype.card (Label F.n)) := by
    simp only [Label, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact ⟨F.n+1, Nat.mul_two _⟩
  choose g inv diff keep using fun F ↦ finish (f F) (even F)
  let M : Family h k := fun F ↦ ⟨g F, inv F, diff F⟩
  refine ⟨M, ?_⟩
  intro X A P obs loc i b
  obtain ⟨j,next,hit⟩ := given obs loc i b
  refine ⟨j,next,?_⟩
  have back := exactPartner f given obs loc j i (!b) (nearest obs b i j next).1
  simp only [Bool.not_not] at back
  have apart : ∀ᶠ x in A.G.one, i.idx x ≠ j.idx x := by
    apply Ultrafilter.eventually_not.mpr
    intro eq
    have close := equivalences.2.2.1 i j eq
    have stay := equivalences.2.1.refl j
    exact (sideOrder obs b).2.1 j (((sideOrder obs b).2.2.2 i j j j close stay).mp next.2.1)
  filter_upwards [hit, back, apart, i.room 0, j.room 0] with x forward reverse ne hi hj
  apply Eq.trans (keep (A.world x) _ ?_ ?_) forward
  · rw [forward]
    intro eq
    have sites := congrArg Prod.fst eq
    change site (A.world x) (j.idx x) = site (A.world x) (i.idx x) at sites
    apply ne
    have left := site_val (A.world x) (i.idx x) hi.1.le (by omega)
    have right := site_val (A.world x) (j.idx x) hj.1.le (by omega)
    exact left.symm.trans (by rw [← sites]; exact right)
  · rw [forward]
    exact reverse

end GroupOptimization.GeneralDeltaIP.Partners
