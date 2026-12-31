import GeneralDeltaChallenges.CellComparison
import GeneralDeltaIP.CellBound.Results
import GeneralDeltaIP.FlagLaws.Results
import GeneralDeltaIP.FlagDual.Results
import GeneralDeltaIP.Flags.Bounds
import GeneralDeltaIP.Clique.Assembly

/-! # A large clique via the existing cells and the binary flag test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair

open Finset Matrix Module Binary Function
open scoped Classical

open Cap Saturation

theorem cellComparison : CellComparison := by
  intro test k b d
  obtain ⟨a,ha⟩ := test (k + 2 * b) (d + 3)
  refine ⟨b + a,?_⟩
  intro ι _ U J hk hd hj
  have hf : Flag.nonregularity J ≤ k + 2 * b := by
    apply (Flag.lipschitz J U).trans
    refine Nat.add_le_add hk ((codimSum_le_twice_distance J U).trans ?_)
    rw [distance_comm]
    exact Nat.mul_le_mul_left 2 hd
  exact (regularDistance_triangle U J).trans
    (Nat.add_le_add hd (ha J hf hj.internalTest))

theorem cellCase : CellCase := by
  intro covers test D g hD hg _
  obtain ⟨b,l,N,hcover⟩ := covers D hD
  let d := g (2 + 2 * b)
  let n := N + l + d + 4
  obtain ⟨a,ha⟩ := cellComparison test (2 * D - 2) b d
  refine ⟨n+1,a,by unfold n; omega,?_⟩
  intro ι _ L hL hc hm
  have hmodel := hcover n (by unfold n; omega) L hL hm
  obtain ⟨C,V,i,j,tag,A,W,f,_,hd,he,hc',hs⟩ :=
    hmodel.bounded_cells hc hg (by unfold n d; omega)
  have hf := cappedFlags D L (rho_le_iff.mp hL)
  have h : Flag.nonregularity (dual (modTwo L)) ≤ 2 * D - 2 :=
    (Flag.dual_eq _).trans_le (hf.1.trans hf.2)
  have hδ := ha (dual (modTwo L)) (dual W) h (by rwa [distance_dual])
    ⟨C,V,i,j,tag,A,f,he,hc',hs⟩
  rwa [regularDistance_dual] at hδ

theorem cellReduction : CellReduction :=
  fun h t e ↦ Clique.cases_iff.mpr ⟨cellCase h t,e⟩

end GroupOptimization.GeneralDeltaIP.Pair
