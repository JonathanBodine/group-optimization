import GeneralDeltaIP.FlowCertificate.Hits
import GeneralDeltaIP.FlowCertificate.Report

/-! # Computing the signed price certificate without expanding integer heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem reportCode {Z : ∀ i, FiniteLP.Witness (Row (Fin (m i))) (Col (Fin (n i)) (Fin (m i)))}
    (a : SP E (fun i ↦ graphCode (f i)))
    (z : SP E (fun i ↦ .pair (.rat (Z i).p) ((cN (n i) (m i)).weights (Z i).x))) :
    SP E (fun i ↦ (report (f i) (Z i)).encode) := by
  have hn : SP E (fun i ↦ .idx (n i)) := a.fst
  have hm : SP E (fun i ↦ .idx (m i)) := a.snd.len
  have height := heightCode hn hm z.snd
  have κ : SP E (fun i ↦ .rat ((report (f i) (Z i)).scale)) :=
    z.fst.congr fun _ ↦ by simp [report]
  suffices SP E (fun i ↦ .vec (m i) fun e ↦ .vec (n i) fun v ↦
      .pair (.bit (decide ((report (f i) (Z i)).active e v)))
        (.mask ((report (f i) (Z i)).shore e v))) from
    (κ.both (priceCode hn z.snd)).both (height.both this)
  refine hm.vec fun D h j ↦ ?_
  have column : SP D (fun i ↦ .integerVector (f i.1 i.2).val) := (a.snd.pull h).get j
  have pos := ((Run.zeroQ D).ltQ ((height.pull h).entry j))
  have levels := levelCode (hn.pull h) (z.snd.pull h) j
  refine (hn.pull h).vec fun _ l v ↦ ?_
  have set := cutCode (levels.pull l) v
  have gate := (pos.pull l).conj (hitCode (column.pull l) set)
  refine Run.both (P := fun _ _ ↦ True) ?_ set
  exact gate.iff fun _ ↦ by simp [report]

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
