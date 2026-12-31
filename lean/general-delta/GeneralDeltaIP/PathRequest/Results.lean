import GeneralDeltaChallenges.PathOptionsCode
import GeneralDeltaIP.PathSize.Results
import GeneralDeltaIP.SignFinish.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private structure Request (k p : ℕ) where
  r : ℕ
  n : ℕ
  D : Matrix (Fin r) (Fin n) (ZMod 2)
  P : Plan n k p

variable {k p : ℕ}

private def Request.dim (u : Request k p) := u.r + u.n
private def Request.src (u : Request k p) := input u.D u.P

private theorem sourceTime : Time (@Request.dim k p) (fun i ↦ size i.src) := by
  have rows : Time (@Request.dim k p) Request.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have cols : Time (@Request.dim k p) Request.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have mask : Time (@Request.dim k p) (fun i ↦ size (.mask i.P.inner)) := by
    have words : Time (@Request.dim k p) (fun i ↦ (Value.mask i.P.inner).words) := by
      simp only [Value.mask,Value.words,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,mul_one]
      exact (cols.add cols).add (.const 1)
    exact words.add ((Small.const 0).mono fun _ ↦ Finset.sup_le fun _ _ ↦ le_rfl)
  exact PathSize.pair (SignTable.sourceTime (A := Request.D) rows cols)
    (PathSize.pair (PathSize.pair mask
      (PathSize.pts (c := fun i : Request k p ↦ i.P.group) cols (.const k)))
      (PathSize.pair (PathSize.pts (c := fun i : Request k p ↦ i.P.left) (.const k) (.const p))
        (PathSize.pts (c := fun i : Request k p ↦ i.P.right) (.const k) (.const p))))

theorem finishRequest
    (program : ∀ {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
      {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) k p},
      Binary src (fun i ↦ input (D i) (P i)) → Procedure src (fun i ↦ reply (D i) (P i))) :
    Solve k p := by
  have arg : Binary (@Request.src k p) Request.src := Act.arg _ rfl
  obtain ⟨y,exec,ok⟩ := Procedure.iff_binary.mp (program (D := Request.D) (P := Request.P) arg)
  have words : Time (@Request.dim k p) (fun u ↦ u.src.words) :=
    sourceTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.dim Request.src words) y := exec.rescale sourceTime
  obtain ⟨q,a,b,run⟩ := Act.finish active ok
  exact ⟨q,a,b,fun {_ _} D P ↦ run ⟨_,_,D,P⟩⟩

end GroupOptimization.GeneralDeltaIP.PathPlacement
