import GeneralDeltaIP.AstraHost.Network

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Locating and orienting the common star -/

def Leg.code {m : ℕ} {B : Board m} (L : Leg B) :=
  Value.pair (numbers L.G.tail) (.pair (numbers L.G.head) (tab L.U))

namespace Code

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {B : ∀ u, Board (m u)} {L : ∀ u, Leg (B u)}

theorem allNegative {r : ∀ u, Fin ((B u).d+1)} (hm : SP E (fun u ↦ .idx (m u+1)))
    (x : SP E (fun u ↦ .mat (overQ (L u).X))) (hr : SP E (fun u ↦ .idx (r u).val)) :
    SP E (fun u ↦ .bit (decide (∀ j : Fin (m u), (L u).X (r u) j.succ = -1))) := by
  have h : SP E (fun u ↦ .idx (m u)) := hm.sub (Run.const E 1)
  have w := x.line hr
  refine (h.all (R := fun u j ↦ (L u).X (r u) j.succ = -1) ?_).congr fun u ↦ ?_
  · intro D l i
    exact (((w.pull l).entry (j := fun u ↦ u.2.succ) (i.add (Run.const D 1))).eqQ
      (Run.literalInt D (-1))).iff fun _ ↦ by simp [overQ]; norm_cast
  exact congrArg Value.bit (decideEq _ _)

theorem oriented (hc : SP E (fun u ↦ (L u).code))
    (hb : SP E (fun u ↦ (B u).code)) : SP E (fun u ↦ (L u).oriented.code) := by
  have hm := terminals hb
  have U : SP E (fun u ↦ .mat (overQ (L u).U)) := hc.snd.snd
  have W : SP E (fun u ↦ .mat (overQ (B u).W)) := hb.snd.snd
  have X := U.representingSeparation_aux_matrixMulZ W hm
  have ok : SP E (fun u ↦ .bit (decide ((L u).normal))) := by
    refine (U.len.any (R := fun u r ↦ ∀ j : Fin (m u), (L u).X r j.succ = -1) ?_).iff fun _ ↦ Iff.rfl
    intro D l i
    exact allNegative (E := D) (m := fun u ↦ m u.1) (B := fun u ↦ B u.1) (L := fun u ↦ L u.1) (r := Sigma.snd) (hm.pull l) (X.pull l) i
  have hd : SP E (fun u ↦ .idx (B u).d) := hb.snd.fst.len
  have neg : SP E (fun u ↦ .mat (overQ (-(L u).U))) := by
    refine (minus (zeroMatrix U.len hd) U hd).congr fun u ↦ ?_
    rw [zero_sub]
  have g : SP E (fun u ↦ (L u).rev.code) := hc.snd.fst.both (hc.fst.both neg)
  refine (ok.ite hc g).congr fun u ↦ ?_
  rw [Leg.oriented]
  split <;> rfl

theorem checks {i : ∀ u, Fin (m u+1)} {r : ∀ u, Fin ((B u).d+1)}
    (hm : SP E (fun u ↦ .idx (m u+1)))
    (x : SP E (fun u ↦ .mat (overQ (L u).X))) (hr : SP E (fun u ↦ .idx (r u).val))
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide ((L u).checks (i u) (r u)))) := by
  have h := (hi.eq (Run.const E 0)).iff (B := fun u ↦ i u = 0) (fun _ ↦ Fin.val_eq_zero_iff)
  have a := allNegative (L := L) hm x hr
  have b := ((x.line hr).entry hi).eqQ (Run.literalInt E 1)
  refine h.branchOn (fun _ l ↦ (a.pull l).iff fun u ↦ ?_) (fun _ l ↦ (b.pull l).iff fun u ↦ ?_)
  · rw [Leg.checks,ite_eq_left u.2]
  · rw [Leg.checks,ite_eq_right u.2]
    simp [overQ]

theorem pins (ok : ∀ u, (L u).normal) (hc : SP E (fun u ↦ (L u).code))
    (hb : SP E (fun u ↦ (B u).code)) :
    SP E (fun u ↦ numbers ((L u).pin (ok u))) := by
  have hm := terminals hb
  have U : SP E (fun u ↦ .mat (overQ (L u).U)) := hc.snd.snd
  have W : SP E (fun u ↦ .mat (overQ (B u).W)) := hb.snd.snd
  have X := U.representingSeparation_aux_matrixMulZ W hm
  refine hm.vec fun D l i ↦ ?_
  let R (t : Steps (fun u ↦ m u+1)) (r : Fin ((B t.1).d+1)) := (L t.1).checks t.2 r
  have ex (t) : ∃ j, R t j := (L t.1).exists_pin (ok t.1) t.2
  have sel := (U.len.pull l).selectIndex (R := R) ex (by
    intro F w r
    exact checks (E := F) (L := fun t ↦ L t.1.1) (r := Sigma.snd) (i := fun t ↦ t.1.2)
      (hm.pull (w.trans l)) (X.pull (w.trans l)) r (i.pull w))
  exact sel

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
