import GeneralDeltaIP.AstraMain.Code

/-! # Theorem 1.1. The full column rank algorithm -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Rows

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP.Certificates TrimodularIP.Program Paper.S1

variable {Δ g : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → GeneralDeltaIP.Instance}
  {F : ∀ i, Pivot.Data (I i)} {L R : ∀ i, Labelling.{0} (I i).n}
  {w : ∀ i, Fractions (I i).n}

def answers (I : GeneralDeltaIP.Instance) (L : Labelling.{0} I.n)
    (w : Fractions I.n) (out : Value) :=
  ∃ a, out = .ipAnswer a ∧ RowAnswer L w I.A (fun _ ↦ none) (some ∘ I.b) a

theorem attainable (solve : BoxSolverAt Δ (Δ * g))
    (u : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (I i).input))
    (hw : Act E (fun i ↦ .fractions (w i)))
    (fp : Act E (fun i ↦ (F i).input))
    (r : Act E (fun i ↦ (R i).input))
    (hp : ∀ i, (I i).Promised Δ) (hg : ∀ i, (L i).m ≤ g)
    (h : ∀ i, (F i).Valid Δ) (hr : ∀ i, QuotientLabelling (L i) (F i).B (R i)) :
    Computes E fun i ↦ answers (I i) (L i) (w i) := by
  obtain ⟨q,d,e,run⟩ := solve
  have req := prepare (w := w) (R := R) h u arg hw fp r
  obtain ⟨out,ho,res⟩ := subroutine req (indexBound arg.fst.len) fun i ↦
    run _ (promised (F i) (w i) (hp i) (hg i) (h i) (hr i))
  choose a he ha using res
  have recov := unpack (a := a) h u fp (actCongr ho he)
  exact ⟨_, recov, fun i ↦ ⟨_, rfl, correct (F i) (w i) (h i) (hr i) _ (ha i)⟩⟩

theorem full (solve : BoxSolverAt Δ (Δ * g))
    (u : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (I i).input))
    (lab : Act E (fun i ↦ (L i).input))
    (hw : Act E (fun i ↦ .fractions (w i)))
    (hp : ∀ i, (I i).Promised Δ) (hg : ∀ i, (L i).m ≤ g) :
    Computes E fun i ↦ answers (I i) (L i) (w i) := by
  let F := fun i ↦ Pivot.data (hp i)
  have h := fun i ↦ Pivot.valid (hp i)
  have fp := Pivot.matrixAct (I := I) u arg.fst hp
  have cap : Act E (fun _ ↦ .idx Δ) := mapAct u u.fst fun D _ ↦ Run.const D Δ
  have sz : Time E.N (fun i ↦ (I i).n + (L i).m + Δ) :=
    ((indexBound arg.snd.snd.len).add ((Small.const g).mono hg)).add (.const Δ)
  obtain ⟨q,d,e,run⟩ := integralityAndLabelWithIndex
  obtain ⟨out,ho,ok⟩ := subroutine ((lab.pair fp.fst).pair cap) sz fun i ↦
    run Δ _ (L i) (F i).B (h i).nonsingular (h i).det_le
  let C := fun i ↦ out i ≠ noResult
  have pair (i) : ∃ v, out i = Value.pair (.bit (decide (C i))) v := by
    rcases ok i with ⟨e,-⟩ | ⟨R,e,-⟩
    · exact ⟨.bit false, by simp [C,e,noResult]⟩
    exact ⟨R.input, by simp [C,e,withResult,noResult]⟩
  choose v eq using pair
  refine branchAct (C := C) (actCongr ho eq).fst ?_ ?_
  · have valid (i : {i // C i}) : ∃ R, out i.1 = withResult R.input ∧
        QuotientLabelling (L i.1) (F i.1).B R := (ok i.1).resolve_left (fun x ↦ i.2 x.1)
    choose R hR using valid
    exact attainable (w := fun i : {i // C i} ↦ w i.1) (F := fun i ↦ F i.1)
      (L := fun i ↦ L i.1) (R := R) solve (actOn u C) (actOn arg C) (actOn hw C)
      (actOn fp C) (actCongr (actOn ho C) (fun i ↦ (hR i).1)).snd
      (fun i ↦ hp i.1) (fun i ↦ hg i.1) (fun i ↦ h i.1) (fun i ↦ (hR i).2)
  refine ⟨_, actOn ho (fun i ↦ ¬ C i), fun i ↦ ?_⟩
  have e : out i.1 = noResult := not_not.mp i.2
  refine ⟨.infeasible, e, fun x hx ↦ ?_⟩
  rcases ok i.1 with ⟨-,hn⟩ | ⟨R,hy,-⟩
  · exact hn ⟨x, hx.2⟩
  simp [e, noResult, withResult] at hy

end GroupOptimization.GeneralDeltaIP.Astra.Rows
