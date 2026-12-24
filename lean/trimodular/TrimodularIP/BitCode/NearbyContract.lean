import TrimodularChallenges.Nearby
import TrimodularIP.SupportCode.Rows
import TrimodularIP.BitCode.Strong
import TrimodularIP.SearchCode.SlackFractions

/-! # Lemma 3.3 with ordinary input arrays for both procedures -/

noncomputable section

namespace GroupOptimization.TrimodularIP

open Matrix Circuits GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra
open Margin UnitBox UnitBox.Chart UnitBox.SupportCode _root_.GroupOptimization.TrimodularIP.Positive
open scoped Classical

namespace RepresentativeQuery

variable (I : RepresentativeQuery)

theorem frame : I.X.Frame (liftQ I.v) I.B I.D I.z I.p := by
  refine ⟨original_bounds I.minors,?_,I.chart.origin,I.chart.denom,I.chart.prime,
    I.chart.det,I.chart.positions,I.chart.tu,I.chart.identity,I.chart.congruence⟩
  obtain ⟨b,hb⟩ := I.basis
  rw [hb]
  exact (I.X.tight_selection _).trans fun i ↦ ⟨b i,1,abs_one,fun _ ↦ (one_mul _).symm⟩

theorem positive : 0 < I.n := by
  by_contra hn
  have : IsEmpty (Fin I.n) := ⟨fun i ↦ hn (Nat.zero_le _ |>.trans_lt i.isLt)⟩
  exact I.test.nonzero (by simp [dotProduct])

def positions := locate I.X I.v (slackFractions I.X I.u)

def picked := chosen (Pad.matrix I.D) I.r (clamp I.positions.val)

theorem close : ∃ μ, I.X.CloseRows (liftQ I.u.val) I.K I.picked I.p μ := by
  have hs : liftQ (slackFractions I.X I.u).val = I.X.slack (liftQ I.u.val) := by
    rw [slack_values]
    exact funext (slacks_eq _ _)
  have hx : liftQ I.positions.val =
      realMat (Pad.matrix I.D) *ᵥ coordinatesOf I.B (liftQ I.v) (liftQ I.u.val) :=
    locate_val I.chart hs
  refine selected_close (r := I.r) (x := clamp I.positions.val) I.chart I.test
    I.feasible (fun _ ↦ le_max_left _ _) ?_ I.congruence I.budget
  ext j
  have value := (congrFun hx j.val).trans (Pad.same j I.D _)
  change (I.positions.val j.val : ℝ) = _ at value
  change ((max 0 (I.positions.val j.val) : ℚ) : ℝ) = _
  have hn : 0 ≤ I.positions.val j.val := by
    have he : 0 ≤ (I.positions.val j.val : ℝ) := by
      rw [value]
      exact (I.chart.bounds I.feasible).1 j
    exact_mod_cast he
  rw [max_eq_right hn]
  exact value

theorem prepare : Binary input (fun i ↦ .mask i.picked) := by
  have a : Binary input input := Act.arg _ rfl
  have seed := Program.seedOfFractions (w := RepresentativeQuery.u) a.snd.fst (fun i ↦ i.positive)
  refine Binary.map seed a fun E g ↦ ?_
  have b := g.fst
  have u := g.snd.fst
  have v := g.snd.snd.fst
  have B := g.snd.snd.snd.fst
  have hs := slackFractionCode b u
  have hx := locateCode b v hs
  have hd := positionsCode b v B (fun i ↦ i.frame)
  exact chosenAllCode hd g.snd.snd.snd.snd (clampCode hx.fractionValues)

end RepresentativeQuery

def BitQuery.referenceInput {K : ℕ} (I : BitQuery K) : Nearby.Reference K :=
  ⟨I.m,I.n,I.X,I.w,I.t,I.u,I.J,⟨I.full,I.minors⟩,I.close⟩

theorem nearbyBitAssignments : NearbyBitAssignments := by
  constructor
  · intro K _
    obtain ⟨q,d,e,h⟩ := Nearby.Reference.timedStrong K
    obtain ⟨p,a,r⟩ := Nearby.Reference.timedStrongShort K
    refine ⟨⟨q,d,e,fun I ↦ h I.referenceInput⟩,p,a,fun c ↦ ?_⟩
    obtain ⟨b,run⟩ := r c
    exact ⟨b,fun I ↦ run I.referenceInput⟩
  obtain ⟨program,d,e,h⟩ := RepresentativeQuery.prepare.finish
  refine ⟨program,d,e,fun I ↦ ?_⟩
  obtain ⟨cost,out,he,hc,ht,hb,ho⟩ := h I
  exact ⟨cost,out,he,hc,ht,hb,I.picked,ho,I.close⟩

end GroupOptimization.TrimodularIP
