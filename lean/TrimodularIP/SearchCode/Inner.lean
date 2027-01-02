import TrimodularIP.SearchCode.InnerCode
import TrimodularIP.FallbackCode.Applied

/-! # Lemma 3.4. The binary-time price search with three distinct outcomes -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

namespace InnerInput
variable {T : ℕ} (I : InnerInput T)

theorem expensive : PriceJob.Fallback (@job T) := by
  exact FallbackCode.timedFallback
    (X := fun i : InnerInput T ↦ i.X) (v := fun i ↦ liftQ i.v)
    (u := fun i ↦ liftQ i.u.val) (w := fun i ↦ i.w) (s := fun i ↦ i.s.val)
    (x := fun i ↦ i.x) (t := fun i ↦ i.t) (T := fun _ ↦ T)
    (fun i ↦ i.valid.full) (fun i ↦ i.valid.minors) (fun i ↦ i.chart)
    (fun i ↦ i.test) (fun i ↦ i.query.1) (fun i ↦ i.slack) (fun i ↦ i.position)
    (fun i ↦ (Chart.loose i.frame (Chart.row i.loose)).choose_spec.2.2)
    (fun i ↦ i.pos) (fun i ↦ pad_mass i.mass)

theorem reply {out : Value} (h : I.job.problem.result out) : I.answer out := by
  rcases h with ⟨a,rfl,ha⟩|⟨rfl,he⟩
  · change Nearby.answer I.X I.w I.t (liftQ I.u.val) a at ha
    rcases ha with ⟨x,rfl,hx⟩|⟨c,rfl,hc⟩
    · exact ⟨some (.inl x),rfl,hx⟩
    exact ⟨some (.inr c),rfl,hc⟩
  apply I.certificate
  rintro ⟨c,hc⟩
  have e : c ∈ I.job.problem.S := hc
  rw [he] at e
  exact e

end InnerInput

/-- A uniform executable for every fixed trial value. The alternative
without a point or cut certifies infeasibility for the original price
variables. The existence implication applies when the trial covers either the true bound or the row count. -/
theorem timedInnerPriceSearch (T : ℕ) :
    Procedure (@InnerInput.source T) (@InnerInput.answer T) := by
  have run := PriceJob.inner (G := @InnerInput.job T) InnerInput.expensive
    (fun i ↦ ⟨_,_,pad_mass i.mass⟩)
  exact (run.pre (InnerInput.prepare T)).mono fun i _ h ↦ i.reply h

end GroupOptimization.TrimodularIP.UnitBox
