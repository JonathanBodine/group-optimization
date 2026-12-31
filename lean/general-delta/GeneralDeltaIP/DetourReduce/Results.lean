import GeneralDeltaIP.DetourRank.Results
import GeneralDeltaIP.DetourDeletion.Results
import GeneralDeltaIP.DetourObserve.Results
import GeneralDeltaIP.DetourPoint.Results
import GeneralDeltaIP.DetourWeave.Results
import GeneralDeltaIP.DetourNear.Results
import GeneralDeltaIP.DetourDouble.Results

/-! # Selecting simultaneous columns in the binary reduction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

theorem reduce : Reduce := by
  intro E V I _ _ _ a z e C S o d n outside bypass neutral cap thin tested
  let U := modTwo (model a z e C)
  obtain ⟨dim,loss,ker⟩ := modelRank a z e C d bypass neutral cap
  have select (v : V) :
      ∃ (c : ZMod 2) (y : Bits I), v ∈ S → candidates C v y ∧
        Sum.elim (c • point (rest e a) (rest e z) v) y ∈ U := by
    by_cases hv : v ∈ S
    · obtain ⟨c,y,h⟩ := reducePoint a z e C v (tested v hv).1
      exact ⟨c,y,fun _ ↦ h⟩
    exact ⟨0,0,fun h ↦ (hv h).elim⟩
  choose c y rule using select
  let Y := {v ∈ S | c v = 1}
  have sub : Y ⊆ S := fun _ h ↦ h.1
  have bad : (S \ Y).ncard ≤ 2^(Nat.log 2 d)*n := by
    have thin' : Thin C (S \ Y) n := by
      intro i
      exact (Set.ncard_le_ncard (show {v ∈ S \ Y | C i v ≠ 0} ⊆ {v ∈ S | C i v ≠ 0} from
        fun _ h ↦ ⟨h.1.1,h.2⟩)).trans (thin i)
    refine fewMissing U C _ y n _ ker thin' (fun v hv ↦ (rule v hv.1).1) ?_
    intro v hv
    have zero : c v = 0 := by
      have notOne : c v ≠ 1 := fun h ↦ hv.2 ⟨hv.1,h⟩
      exact (by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) _ notOne
    simpa [zero] using (rule v hv.1).2
  have compat : Compatible (rest e a) (rest e z) U Y y := by
    intro v hv
    simpa [hv.2] using (rule v hv.1).2
  obtain ⟨A,even,same,cover⟩ :=
    weave (rest e a) (rest e z) U Y y o (fun h ↦ outside (sub h)) compat
  have agree (v) (hv : v ∈ Y) : candidates C v (column A v) := by
    rw [same v hv]
    exact (rule v hv.1).1
  refine ⟨A,Y,sub,?_,even,?_,?_,?_⟩
  · have := Set.ncard_sdiff_add_ncard_of_subset sub
    omega
  · intro i
    refine (Set.ncard_le_ncard ?_).trans (thin i)
    exact fun v hv ↦ ⟨sub hv.1,fun eq ↦ hv.2 ((agree v hv.1).2.1 i eq)⟩
  · intro v hv
    exact ⟨(agree v hv).1,(agree v hv).2.2 (tested v (sub hv)).2⟩
  rw [reinsert]
  exact near _ _ _ _ _ dim loss even bypass cover

theorem sparseReadings : SparseReadings := by
  intro d p
  obtain ⟨h,n,thin⟩ := thinRows d
  obtain ⟨h',b,count⟩ := binaryLimit (moved d p) n
  refine ⟨max h h',b + 2 * (2^(Nat.log 2 d)*n),?_⟩
  intro E V I _ _ _ a z e C S o outside bypass neutral cap ban mobile test
  have domain : Mobile a z S h := by
    intro R J _ _ bound
    exact mobile (bound.trans (le_max_left h h'))
  obtain ⟨A,Y,sub,size,even,few,hit,price⟩ :=
    reduce a z e C S o d n outside bypass neutral cap (thin a z e C S bypass neutral cap domain) test
  have moves : Mobile a z Y h' := by
    intro R J _ _ bound x g inj inc
    exact mobile (bound.trans (le_max_right h h')) x g inj (inc.trans sub)
  have final := count a z A Y even moves (afterRepair e _ _ d p price ban) few hit
  omega

theorem onMinor : OnMinor := by
  intro d p
  obtain ⟨h,b,solve⟩ := sparseReadings d ((2*Nat.log 2 d+1)*p)
  refine ⟨h,b,?_⟩
  intro E V I F _ _ _ _ a z e C S o L out cap ban bypass neutral minor
  obtain ⟨small,exclude⟩ := minorControl L _ d p cap ban minor
  exact solve a z e C S o out bypass neutral small exclude

end GroupOptimization.GeneralDeltaIP.Detour
