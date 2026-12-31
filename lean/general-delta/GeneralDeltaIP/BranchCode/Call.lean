import GeneralDeltaIP.BranchCode.Validate
import GeneralDeltaIP.PanelRead.Results

/-! # Forming a legal comparison query and filtering its reply -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Panel

open Matrix GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {D : Ω → Panel} {k L M : ℕ}
  {I : ∀ i, Box (D i).J.n} {c : ∀ i, Fin (D i).J.n → ℤ} {v : ∀ i, Fin (D i).j → ℤ}

theorem retargetCode {f : ∀ i, Fin (D i).J.h → ℤ} {t : ∀ i, Fin (D i).J.r → ℤ}
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (values : Binary src (fun i ↦ .pair (.integerVector (f i)) (.integerVector (t i)))) :
    Binary src (fun i ↦ ((D i).J.retarget (f i) (t i)).query (I i) (c i)) := by
  have data := arg.fst.fst
  have rows := data.snd.snd.snd.snd
  have tail := rows.fst.pair (values.fst.pair rows.snd.snd)
  have body := data.snd.snd.fst.pair (data.snd.snd.snd.fst.pair tail)
  exact (data.fst.pair ((data.snd.fst.fst.pair values.snd).pair body)).pair arg.fst.snd

theorem offerCode {P : Task → Prop} (solver : UniformExact P)
    (h : ∀ i, (D i).Valid k L) (hw : ∀ i a j, |(D i).J.W a j| ≤ (M : ℤ))
    (cover : ∀ i, (D i).Covers P M)
    (arg : Binary src (fun i ↦ (D i).input (I i) (c i)))
    (target : Binary src (fun i ↦ .integerVector (v i))) :
    Procedure src (fun i ↦ (D i).Offer (I i) (c i) (v i)) := by
  obtain ⟨f,t,values,read⟩ := readsCode M h hw arg target
  have query := retargetCode (f := f) (t := t) arg values
  obtain ⟨q,d,e,run⟩ := solver
  exact validate h read arg (Procedure.pre
    ⟨q,d,e,fun i ↦ run _ (cover i (f i) (t i) (read i).1) (I i) (c i)⟩ query)

end GroupOptimization.GeneralDeltaIP.Gain.Panel
