import GeneralDeltaIP.AstraHost.Recover

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Computing all coupling rows and terminal lists -/

namespace Code

variable {Ω : Type} {E : Env Ω} {v m d : Ω → ℕ} {C : ∀ u, Config (m u)}
    {N : ∀ u, Network (C u).toBoard}

theorem endsCode {T : ∀ u, Mat ℤ (d u) 3} (h : SP E (fun u ↦ .mat (overQ (T u)))) :
    SP E (fun u ↦ .mask (endpoints (T u))) := by
  refine h.len.mask fun D l i ↦ ?_
  refine ((Run.const D 3).any (R := fun t j ↦ T t.1 t.2 j ≠ 0) ?_).iff
    fun _ ↦ by simp [endpoints]
  intro F k j
  exact (((((h.pull l).line i).pull k).entry j).eqQ (Run.literalInt F 0)).neg.iff
    fun _ ↦ by simp [overQ]

theorem deployed {D : ∀ u, Mat ℤ (v u) (m u+1)}
    (a : SP E (fun u ↦ .mat (overQ (D u)))) (hc : SP E (fun u ↦ (C u).code))
    (h : SP E (fun u ↦ (N u).code)) :
    SP E (fun u ↦ (deploy (D u) (C u) (N u)).code) := by
  have M : SP E (fun u ↦ .mat (overQ (C u).M)) := hc.snd.fst
  have P : SP E (fun u ↦ .mat (overQ (C u).P)) := hc.snd.snd.fst
  have I : SP E (fun u ↦ numbers (C u).I) := hc.snd.snd.snd.fst
  have o : SP E (fun u ↦ numbers (C u).owner) := hc.snd.snd.snd.snd.fst
  have T : SP E (fun u ↦ .vec (C u).t fun i ↦ tab ((C u).T i)) := hc.snd.snd.snd.snd.snd
  have U : SP E (fun u ↦ .mat (overQ (N u).U)) := h.snd.snd.fst
  have p : SP E (fun u ↦ numbers (N u).p) := h.snd.snd.snd
  have one := U.len.representingSeparation_aux_identityZ
  have R : SP E (fun u ↦ .mat (overQ (place (N u).p))) :=
    one.representingSeparation_aux_columnsZ p
  have rt : SP E (fun u ↦ .mat (overQ (place (N u).p)ᵀ)) := R.transposed p.len
  have old := a.representingSeparation_aux_matrixMulZ rt U.len
  have new := minus one (R.representingSeparation_aux_matrixMulZ rt U.len) U.len
  have w := U.representingSeparation_aux_matrixMulZ P o.len
  have hP := old.representingSeparation_aux_matrixMulZ w o.len
  have hQ := new.representingSeparation_aux_matrixMulZ w o.len
  have s : SP E (fun u ↦ .vec (C u).t fun i ↦ .mask (endpoints ((N u).U * (C u).T i))) := by
    refine T.len.vec fun F l i ↦ ?_
    have t : SP F (fun j ↦ .mat (overQ ((C j.1).T j.2))) := (T.pull l).get i
    exact endsCode ((U.pull l).representingSeparation_aux_matrixMulZ t (Run.const F 3))
  exact o.len.both (U.len.both (M.both (hP.both (hQ.both
    (o.both ((compose o I).both ((rows old new).both s)))))))

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
