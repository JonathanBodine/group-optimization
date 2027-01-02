import TrimodularChallenges.CapsMaximum
import TrimodularIP.Caps.PublicSpokes
import TrimodularIP.Obstruction.LinkageContract

/-! # Claims 7.G and 7.H directly from the cap and labeling bounds -/

namespace GroupOptimization.TrimodularIP

open Filter Finset Sites Sites.Projection

theorem eventualFiveSiteCap : EventualFiveSiteCap := by
  intro A hg hl hw
  filter_upwards [hw.eventually (eventually_gt_atTop
    (Caps.fiveThreshold (Caps.overlapBound 234) : ℝ))] with t ht
  change _ < (A t).Wstar at ht
  rw [SiteSystem.weight_eq] at ht
  have hc : Caps.Complete (hg t).localData := fun i hi j hj hn ↦
    ((hg t).linked_iff hi hj hn).mp (hl t i hi j hj hn)
  obtain ⟨S,hS,h5⟩ := Caps.existsFive (hg t).globalData hc ht
  exact ⟨S,((hg t).toLocal.cap_iff _).mpr hS,h5⟩

theorem absenceOfMarkedTriples : AbsenceOfMarkedTriples := by
  intro A h hx hl S ho hs hm
  have ht := h.noTwo_iff.mpr (no_two h.localData hx)
  have hc : Caps.Complete h.localData := fun i hi j hj hn ↦
    (h.linked_iff ht hi hj hn).mp (hl i hi j hj hn)
  have c : Caps.Core h.localData S := ⟨(h.ordinary_iff S).mp ho,hs,
    fun T hT ↦ hm T ((h.cap_iff _).mpr hT)⟩
  obtain ⟨L,w⟩ := c.pairLabels hx hc
  refine ⟨⟨L,fun x hX ↦ ⟨w.nonempty _ hX,w.inside _ hX,w.small _ hX⟩,w.self,?_⟩,
    fun T hT ht' ↦ w.noMarks hx T hT ((h.marked_iff T).mp ht')⟩
  intro i hi j hj hn
  obtain ⟨a,hf,ha⟩ := w.witness i hi j hj hn
  exact ⟨a,hf,fun x hX ↦ (h.through_iff a x).trans (ha x hX)⟩

end GroupOptimization.TrimodularIP
