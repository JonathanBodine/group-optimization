import GeneralDeltaChallenges.FlowPrivate
import GroupOptimization.GroupConstrainedIP.Lemmas.RealizedTransfers
import GroupOptimization.GroupConstrainedIP.Lemmas.ModifiedTransfers

/-! # Passing from integral changes to the splitting lists of Paper II -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.FlowPrivate

open Matrix PortMap Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open ResiduePatterns
open scoped Classical


namespace Menu

open Finset
variable {G : Type} [AddCommGroup G] {T : Menu G}

theorem Exchange.splitting (h : T.Exchange) (pos : 0 < T.size) :
    (T.table pos).Splitting := by
  rintro q a c r b p ⟨i,eq⟩ ⟨j,eq'⟩
  change T.entry i = _ at eq
  change T.entry j = _ at eq'
  rw [← eq,← eq']
  obtain ⟨d,v,k,w,hv,hk,hw,units,sub⟩ := h i j
  refine ⟨⟨d,v,k⟩,hv,hk,units,?_⟩
  intro s _ block
  choose cost rows best using fun t ↦ sub (univ.filter fun l ↦ block l = t)
  refine ⟨fun t ↦ cost t,fun t ↦ ?_,?_⟩
  · obtain ⟨u,hu,ha,he⟩ := rows t
    refine ⟨u,?_⟩
    change T.entry u = _
    simp only [entry,hu,ha,he]
  have le : ∑ t, (cost t - T.c i) ≤ T.c j - T.c i := by
    rw [← hw,← sum_fiberwise univ block w]
    exact sum_le_sum (fun t _ ↦ sub_le_iff_le_add'.mpr (best t))
  simp only [entry]
  exact_mod_cast le

end Menu

end GroupOptimization.GeneralDeltaIP.FlowPrivate
