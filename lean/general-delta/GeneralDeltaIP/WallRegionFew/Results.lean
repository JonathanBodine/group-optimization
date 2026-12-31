import GeneralDeltaChallenges.WallRegionTest
import GeneralDeltaIP.WallRegionWords.Results
import GeneralDeltaIP.WallRegionRank.Results
import GeneralDeltaIP.WallRegionRoots.Results
import GeneralDeltaIP.PortCutSquares.Results

/-! # Separated clear sites give independent tests on the shore -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Relations Tracks Wall
open scoped Classical

theorem few_of_tests (zero : IsZero) (indep : Independent) : Few := by
  intro a m t P S A sub separate
  choose i physical v ne owner hit using fun j : A ↦ (sub j.property).1
  have apart (j k : A) (diff : j ≠ k) : ¬ far a (P.own (v j)) (P.own (v k)) := by
    rw [owner,owner]
    exact separate j j.property k k.property (fun eq ↦ diff (Subtype.ext eq))
  obtain ⟨z,valid,onto⟩ := indep a m t P S i v physical ne hit apart
  obtain ⟨b,_⟩ := PortCut.corner (12*t) (by have := P.high; omega)
  let g := LinearMap.pi fun j ↦ P.test S (z j)
  have mask (x : Bits P.Labels) : g (S.indicator x) = g x := by
    have twice : S.indicator (S.indicator x) = S.indicator x := by
      funext e
      by_cases he : e ∈ S <;> simp [he]
    funext j
    simp only [g,LinearMap.pi_apply,Panel.test,LinearMap.coe_mk,AddHom.coe_mk,twice]
  have full : (P.solutions.map P.output).map g = ⊤ := by
    rw [(grounded a m t P).1]
    exact onto
  have bound := readRank P.solutions P.output S (P.zeroAt S b) g mask full (by
    intro x hx off rootsZero
    funext j
    have clear : P.own (v j) ∈ P.clear S := by rw [owner]; exact sub j.property
    exact zero a m t P S b (i j) (v j) (z j) (physical j) (ne j) (hit j) clear
      (valid j).1 (valid j).2 x hx off rootsZero)
  rw [Nat.card_coe_set_eq,(grounded a m t P).1,Nat.card_coe_set_eq] at bound
  exact bound.trans (Nat.add_le_add_left (rootsBound _ P.lengths (P.groups S) b).1 _)

end GroupOptimization.GeneralDeltaIP.WallRegion
