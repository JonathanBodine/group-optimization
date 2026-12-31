import GeneralDeltaChallenges.ForestForm
import GeneralDeltaIP.ForestSignProduct.Results
import GeneralDeltaIP.ForestTurn.Results

/-! # Computing normalized charts on the common forest -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open ForestLift StarCode GroupSFM GroupSFM.Machine Gain.Reading
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    {J : ∀ i, Fin (m i) → Finset (Fin (N i))} {T : ∀ i, ForestLift.Tree (Fin (m i))}
    {M : ∀ i, Fin (m i) → Fin (N i) → ℚ} {w : ∀ i, Fin (m i) → ℚ}
    {e : ∀ i, Fin (N i)} {v : ∀ i, Fin (m i)}

private theorem paintCode (chart : SP E (fun i ↦ makeChart (M i)))
    (key : SP E (fun i ↦ .idx (e i).val)) (vertex : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .rat (paint (M i) (e i) (v i))) := by
  have val := (chart.get (i := v) vertex).entry key
  have neg := (Run.oneQ E).negQ
  refine ((val.eqQ neg).ite neg (Run.oneQ E)).congr fun i ↦ ?_
  unfold paint
  split <;> simp [*]

private theorem factorCode (left : SP E (fun i ↦ Path.labels (a i)))
    (right : SP E (fun i ↦ Path.labels (z i))) (chart : SP E (fun i ↦ makeChart (M i))) :
    SP E (fun i ↦ .rats (factor (a i) (z i) (M i))) := by
  refine left.len.vector fun _ l e ↦ ?_
  have p := (left.pull l).get (i := fun i ↦ i.2) e
  have q := (right.pull l).get (i := fun i ↦ i.2) e
  exact ((paintCode (chart.pull l) e p).mulQ (paintCode (chart.pull l) e q)).negQ

private theorem jumpCode (left : SP E (fun i ↦ Path.labels (a i)))
    (right : SP E (fun i ↦ Path.labels (z i)))
    (keys : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask (J i v)))
    (chart : SP E (fun i ↦ makeChart (M i))) :
    SP E (fun i ↦ .rats (jump (a i) (z i) (J i) (M i))) := by
  have factors := factorCode left right chart
  refine keys.len.vector fun _ l v ↦ ?_
  exact signProduct (factors.pull l) ((keys.pull l).get (i := fun i ↦ i.2) v)
    (fun i ↦ factorSign _ _ _)

private theorem turnCode (known : Known E T) (weights : SP E (fun i ↦ .rats (w i)))
    (signs : ∀ i v, polarity (w i v)) :
    SP E (fun i ↦ .rats (turn (T i) (w i))) := by
  refine known.paths.len.vector fun _ l v ↦ ?_
  exact signProduct (weights.pull l) ((known.paths.pull l).get (i := fun i ↦ i.2) v)
    (fun i ↦ signs i.1)

private theorem scaleCode (keys : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask (J i v)))
    (chart : SP E (fun i ↦ makeChart (M i))) (weights : SP E (fun i ↦ .rats (w i)))
    (signs : ∀ i v, polarity (w i v)) :
    SP E (fun i ↦ .rats (scale (J i) (M i) (w i))) := by
  refine keys.len.vector fun _ l v ↦ ?_
  have mask := (keys.pull l).get (i := fun i ↦ i.2) v
  refine signProduct (p := fun i e ↦ w i.1 i.2 * paint (M i.1) e i.2) ?_ mask
    (fun i e ↦ mulSign (signs _ _) (paintSign _ _ _))
  refine mask.len.vector fun _ k e ↦ ?_
  exact (((weights.pull l).entry v).pull k).mulQ (paintCode (chart.pull (k.trans l)) e (v.pull k))

private theorem tipCode (known : Known E T) (left : SP E (fun i ↦ Path.labels (a i)))
    (right : SP E (fun i ↦ Path.labels (z i))) (chart : SP E (fun i ↦ makeChart (M i)))
    (weights : SP E (fun i ↦ .rats (w i))) :
    SP E (fun i ↦ .rats (tip (T i) (a i) (z i) (M i) (w i))) := by
  refine left.len.vector fun F l e ↦ ?_
  have p := (left.pull l).get (i := fun i ↦ i.2) e
  have q := (right.pull l).get (i := fun i ↦ i.2) e
  have x := ((weights.pull l).entry p).mulQ (paintCode (chart.pull l) e p)
  have y := ((weights.pull l).entry q).mulQ (paintCode (chart.pull l) e q)
  have valid := known.liveMask.pull l
  refine ((valid.mem p).ite x ((valid.mem q).ite y (Run.oneQ F))).congr fun i ↦ ?_
  by_cases hp : a i.1 i.2 ∈ live (T i.1) <;> by_cases hq : z i.1 i.2 ∈ live (T i.1) <;>
    simp [tip,hp,hq]

theorem formCode : FormCode := by
  intro Ω E N m r H a z J T M src known keys chart
  have ends := src.snd.snd
  have signs := fun i ↦ jumpSign (a i) (z i) (J i) (M i)
  have weights := turnCode known (jumpCode ends.fst ends.snd keys chart) signs
  have scales := scaleCode keys chart weights (fun i ↦ (turn_ok (T i) _ (signs i)).1)
  exact scales.both ((tipCode known ends.fst ends.snd chart weights).both
    (tipCode known ends.snd ends.fst chart weights))

end GroupOptimization.GeneralDeltaIP.ForestCode
