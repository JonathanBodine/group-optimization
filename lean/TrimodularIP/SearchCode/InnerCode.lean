import TrimodularIP.SearchCode.SlackFractions
import TrimodularIP.Adaptive.TokenCode
import TrimodularIP.SearchCode.PriceCertificate
import TrimodularIP.RecoveryCode.Start

/-! # Explicit fraction input for the price search -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

namespace InnerInput
variable {T : ℕ} (I : InnerInput T)

def s := slackFractions I.X I.u
def x := locate I.X I.v I.s

theorem slack : liftQ I.s.val = I.X.slack (liftQ I.u.val) := by
  rw [s,slack_values]
  exact funext (slacks_eq _ _)

theorem position : liftQ I.x.val =
    realMat (Pad.matrix I.D) *ᵥ coordinatesOf I.B (liftQ I.v) (liftQ I.u.val) :=
  locate_val I.chart I.slack

theorem pos : 0 < I.m := by
  obtain ⟨i⟩ := I.loose
  exact lt_of_le_of_lt (Nat.zero_le _) i.val.isLt

theorem positive_dim : 0 < I.n := by
  obtain ⟨j,_⟩ := I.rows.nonzero
  exact lt_of_le_of_lt (Nat.zero_le _) j.isLt

def job := FallbackCode.job I.X I.w I.t I.s.val (liftQ I.v) I.B I.D I.z I.charge
  (liftQ I.u.val) I.x T I.position I.pos

def source := Value.pair (I.X.encoded I.w) (.pair (.rat I.t)
  (.pair (.fractions I.u) (.pair (.rats I.v) (.integerMatrix I.B))))

theorem prepare (T : ℕ) : Binary (@source T) (fun i ↦ i.job.src) := by
  have a : Binary (@source T) (@source T) := Act.arg _ rfl
  have seed := Recovery.seedOfBox (X := fun i : InnerInput T ↦ i.X)
    (fun i ↦ i.valid) (fun i ↦ i.positive_dim) a.fst
  refine Binary.map seed (seed.pair a) fun E g ↦ ?_
  have b := g.snd.fst
  have u := g.snd.snd.snd.fst
  have v := g.snd.snd.snd.snd.fst
  have B := g.snd.snd.snd.snd.snd
  have hs := slackFractionCode b u
  have hx := locateCode b v hs
  have hd := positionsCode b v B (fun i ↦ i.frame)
  have hh := chargeCode b v B (fun i ↦ i.frame) (fun i ↦ i.loose)
    (fun i ↦ (Chart.loose i.frame (Chart.row i.loose)).choose_spec.1)
  have payload := b.both (g.snd.snd.fst.both hs.fractionValues)
  exact g.fst.both (hd.both (hh.both (hx.both ((tokenFixed T b.fst.len).both payload))))

end InnerInput
end GroupOptimization.TrimodularIP.UnitBox
