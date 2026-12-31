import GeneralDeltaIP.PinCode.State
import GeneralDeltaIP.PinCode.Step

/-! # Recovering an optimal word from its value on the integer machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Margin

variable {Ω : Type} {J : Ω → Task}

namespace PinCode

/-- One iteration per coordinate. The immutable input supplies the data,
cost vector and threshold. Only the current box is carried by the loop. -/
theorem sweep (h : DecisionCode J) {Ξ : Type} (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    {src : Ξ → Value} {T : Ξ → ℤ}
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (T i))) :
    Binary src (fun i ↦
      (state (fun B ↦ (J (π i)).answer B (c i) (T i)) (I i) (J (π i)).n).input) := by
  let n := fun i ↦ (J (π i)).n
  let B := fun i ↦ state (fun D ↦ (J (π i)).answer D (c i) (T i)) (I i)
  let x := fun i ↦ (J (π i)).test (I i) (c i) (T i)
  refine arg.seq ?_
  have input : Binary x x := Binary.arg _ _
  have init : Binary x (fun i ↦ (I i).input) := input.fst.snd.fst
  have count : Binary x (fun i ↦ .idx (n i)) := Act.len init.fst
  refine Binary.loop (v := fun i k ↦ (B i k).input) count init ?_ ?_
  · exact ((init.sized.pull Sigma.fst).add (.const 3)).mono fun i ↦ storage _ _
  have d := Binary.arg (fun i : Steps n ↦ x i.1)
    (fun i ↦ .pair (.idx i.2.val) (B i.1 i.2.val).input)
  have fixed := d.fst
  have next := step h (fun i : Steps n ↦ π i.1) (I := fun i ↦ B i.1 i.2.val)
    (c := fun i ↦ c i.1) (T := fun i ↦ T i.1) (j := fun i ↦ i.2)
    ((fixed.fst.fst.pair (d.snd.snd.pair fixed.fst.snd.snd)).pair fixed.snd) d.snd.fst
  exact next.congr fun i ↦ congrArg Box.input (state_succ _ _ i.2).symm

end PinCode

/-- A matching lower bound and attainable budget certify the optimal value.
Testing at V + 1 lets the sweep retain a word of cost at most V. -/
theorem DecisionCode.pin (h : DecisionCode J) {Ξ : Type} (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    {src : Ξ → Value} {V : Ξ → ℤ}
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (hl : ∀ i, (J (π i)).lower (I i) (c i) (V i))
    (hu : ∀ i, ∃ x, (J (π i)).fiber.Exact (I i) x ∧ c i ⬝ᵥ x ≤ V i) :
    Procedure src fun i ↦ (J (π i)).optimal (I i) (c i) := by
  -- Materialize the supplied value once, even when it comes from a search.
  refine Procedure.pre ?_ arg
  let x := fun i ↦ (J (π i)).test (I i) (c i) (V i)
  have input : Binary x x := Binary.arg _ _
  have seed : Binary x (fun _ ↦ Seed.seed true) := input.fst.fst.fst
  have threshold : Binary x (fun i ↦ .rat ((V i + 1 : ℤ) : ℚ)) :=
    Binary.map seed input.snd fun D v ↦ (v.addQ (Run.oneQ D)).congr fun _ ↦ by simp
  have box := PinCode.sweep h π (I := I) (c := c) (T := fun i ↦ V i + 1)
    (input.fst.pair threshold)
  have out := Binary.map seed box.fst fun D y ↦ (Run.yes D).both y
  refine out.result fun i ↦ ?_
  obtain ⟨hy, hc⟩ := PinCode.state_final _ _ _ _ (hu i)
  exact .inr ⟨_, rfl, hy, fun z hz ↦ hc.trans (hl i z hz)⟩

end GroupOptimization.GeneralDeltaIP.Gain
