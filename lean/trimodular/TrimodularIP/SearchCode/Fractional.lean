import TrimodularIP.TestCode.Fractional
import TrimodularIP.SearchCode.StageLabel

/-! # Lemma 3.5. The complete procedure following a fractional optimum -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Stage

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

variable {Ω : Type} {F : Ω → Stage} {src : Ω → Value}
    {c : ∀ i, Fractions (F i).m}

theorem Read.loose (h : Read src F) (priced : FallbackCode.Priced)
    (fallback : FallbackCode.Fallback)
    (hc : Binary src (fun i ↦ .fractions (c i)))
    (hb : ∀ i, (F i).Good (c i)) (hl : ∀ i, (F i).loose) :
    Procedure src (fun i ↦ (F i).accept) := by
  have hp : Binary src (fun i ↦ .bit (decide ((F i).p = 2))) :=
    Binary.map h.seed h.prime (fun E v ↦ v.eqZ (Run.literalInt E 2))
  apply Procedure.branch hp
  · let π := fun i : {i // (F i).p = 2} ↦ i.1
    exact (h.pull π).two priced fallback (hc.pull π)
      (fun i ↦ hb (π i)) (fun i ↦ hl (π i)) (fun i ↦ i.2)
  let π := fun i : {i // (F i).p ≠ 2} ↦ i.1
  have he (i) := (F (π i)).data.prime.resolve_left i.2
  exact (h.pull π).three fallback (fun i ↦ hl (π i)) he
    (fun i ↦ (F (π i)).self_certified (hl (π i)) (he i) (hb (π i)))

theorem Read.run (h : Read src F) (priced : FallbackCode.Priced)
    (fallback : FallbackCode.Fallback)
    (hc : Binary src (fun i ↦ .fractions (c i)))
    (hz : Binary src (fun i ↦ .integerVector (Short.shift (F i).v)))
    (hb : ∀ i, (F i).Good (c i)) :
    Procedure src (fun i ↦ (F i).accept) := by
  apply Procedure.branch h.hasLoose
  · let π := fun i : {i // (F i).loose} ↦ i.1
    exact (h.pull π).loose priced fallback (hc.pull π)
      (fun i ↦ hb (π i)) (fun i ↦ i.2)
  let π := fun i : {i // ¬ (F i).loose} ↦ i.1
  exact (h.pull π).tight (hc.pull π) (hz.pull π) (fun i ↦ hb (π i)) (fun i ↦ i.2)

end GroupOptimization.TrimodularIP.UnitBox.Stage

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open scoped Classical

/-- No success assumption on the trial value T. The branch programs are
uniform in T, with running time charged to the supplied enumeration size. -/
theorem fractionalTrials (priced : FallbackCode.Priced) (fallback : FallbackCode.Fallback) :
    FractionalTrials := by
  intro Ω m n X w t T x c src seed box threshold trial point prices hf hm hv hi hb hg
  have nonempty (i) : ((X i).Relaxed (w i) (t i)).Nonempty := by
    refine ⟨_,liftQ (x i).val,⟨(hv i).1,?_⟩,rfl⟩
    exact sub_nonneg.mp (hg i)
  let F : Ω → Stage := fun i ↦
    ⟨m i,n i,X i,w i,t i,T i,(x i).val,hf i,hm i,hv i,hi i,nonempty i⟩
  have h : Stage.Read src F :=
    ⟨seed,box,threshold,trial,Binary.map seed point fun _ a ↦ a.fractionValues⟩
  have good : ∀ i, (F i).Good (c i) := fun i ↦ ⟨hb i,hg i⟩
  exact @Stage.Read.run Ω F src c h priced fallback prices
    (Chart.shiftBinary seed point) good

end GroupOptimization.TrimodularIP.UnitBox
