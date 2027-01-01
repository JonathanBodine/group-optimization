import GeneralDeltaIP.AstraHost.Round

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Executing the first available absorption -/

namespace Code

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {r : ∀ u, Round (m u)}

theorem prep {C : ∀ u, Config (m u)} (valid : ∀ u, (C u).Valid)
    {k : Ω → ℕ} (small : ∀ u, k u ≤ 2) (early : ∀ u, Earlier (overQ (C u).H) (k u))
    {Y : ∀ u, Finset (Fin (C u).n)} (cut : ∀ u, Sep (overQ (C u).H) (k u) (Y u))
    (hc : SP E (fun u ↦ (C u).code)) (hk : SP E (fun u ↦ .idx (k u)))
    (hy : SP E (fun u ↦ .mask (Y u))) :
    SP E (fun u ↦ (prepare (valid u) (small u) (early u) (cut u)).next.code) := by
  let S (u) : Shore (m u) := ⟨(C u).toBoard,k u,Y u,small u,early u,cut u⟩
  have a := coordinates (S := S) hc.fst hy hk
  have b : SP E (fun u ↦ .mask (target (C u) (Y u))) := by
    refine (a.fst.ite hy hy.findingSeparation_aux_otherShore).congr fun u ↦ ?_
    change (if (C u).holds (Y u) then _ else _) = _
    rw [target]
    split <;> rfl
  exact (absorb (S := fun u ↦ prepare (valid u) (small u) (early u) (cut u)) hc b hk).snd

theorem level (hc : SP E (fun u ↦ (r u).C.code)) :
    SP E (fun u ↦ .idx (r u).k) := by
  have a : SP E (fun u ↦ .mat (r u).A) := hc.fst.snd.fst
  have ok (k) : SP E (fun u ↦ .bit (decide ((r u).hit k))) :=
    (sepCode a (Run.const E k) (cutCode a hc.fst.fst (Run.const E k))).iff fun _ ↦ Iff.rfl
  refine ((ok 0).ite (Run.const E 0) ((ok 1).ite (Run.const E 1)
    ((ok 2).ite (Run.const E 2) (Run.const E 3)))).congr fun u ↦ ?_
  rw [Round.k]
  split_ifs <;> rfl

theorem round (hc : SP E (fun u ↦ (r u).C.code)) :
    SP E (fun u ↦ (r u).advance.C.code) := by
  have hk := level (r := r) hc
  have a : SP E (fun u ↦ .mat (r u).A) := hc.fst.snd.fst
  have hy := cutCode a hc.fst.fst hk
  refine (hk.le (Run.const E 2)).branchOn ?_ ?_
  · intro D l
    have h := prep (E := D) (C := fun u ↦ (r u.1).C) (fun u ↦ (r u.1).valid)
      (k := fun u ↦ (r u.1).k) (fun u ↦ u.2) (fun u ↦ (r u.1).earlier)
      (Y := fun u ↦ cut (r u.1).A (r u.1).k) (fun u ↦ (r u.1).found u.2) (hc.pull l) (hk.pull l)
      (hy.pull l)
    exact h.congr fun u ↦ by rw [Round.advance,dite_eq_left u.2]; rfl
  intro _ l
  exact (hc.pull l).congr fun u ↦ by rw [Round.advance,dite_eq_right u.2]

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
