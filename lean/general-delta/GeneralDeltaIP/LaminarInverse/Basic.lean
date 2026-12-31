import GeneralDeltaChallenges.LaminarStair
import GeneralDeltaIP.LaminarCollapse.Results
import GeneralDeltaIP.RepairUniform.Results

/-! # Ordered triples obstruct repair of the output equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem addConstant [Fintype I] (U : Space I) :
    distance (dual U) (Interpolation.parity U) ≤ 1 := by
  rw [Interpolation.parity,distance_dual,distance_of_le le_sup_left]
  let V := Submodule.span (ZMod 2) {(1 : Bits I)}
  have one : finrank (ZMod 2) V ≤ 1 :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
  change finrank (ZMod 2) ↥(U ⊔ V) - finrank (ZMod 2) U ≤ 1
  omega

theorem stairBound_of_window (three : StairThree) (rank : StairRank) (erase : EraseUpper) :
    StairBound := by
  intro I J _ _ f g e r n pins cost bad
  obtain ⟨R,q,v,inj,st,close⟩ := erase g n bad
  let L := equations q
  have dist : distance (rows g R) (rows f R) ≤ r := by
    rw [distance_comm]
    exact (spanDistance f g R (rows (f-g) Set.univ)
      (fun i _ ↦ Submodule.subset_span ⟨i,Set.mem_univ _,rfl⟩)).trans cost
  have eq : distance (dual L) (dual (rows f R)) ≤ 2 + r := by
    rw [distance_dual]
    exact (distance_triangle _ _ _).trans (Nat.add_le_add close dist)
  obtain ⟨W,gen,near⟩ := pins R
  have nearL : closePairs (dual L) (e+r+3) := by
    refine ⟨W,gen,?_⟩
    have a := (distance_triangle _ _ _).trans (Nat.add_le_add eq (addConstant (rows f R)))
    exact ((distance_triangle _ _ _).trans (Nat.add_le_add a near)).trans (by omega)
  exact (rank q v inj).trans (witnessBound _ _ (three q v inj st) (closePins _ _ nearL _))

theorem reverseLaminar_of_stair (step : StairBound) : ReverseLaminar := by
  intro e
  obtain ⟨k,_,give⟩ := exclusion (fun r ↦ 3*(e+r+3)+1) (by intro r; omega)
  refine ⟨k,?_⟩
  intro I J _ _ _ f pins
  apply give
  intro r _ g cost bad
  exact Nat.not_succ_le_self _ (step f g e r _ pins cost bad)

end GroupOptimization.GeneralDeltaIP.Laminar
