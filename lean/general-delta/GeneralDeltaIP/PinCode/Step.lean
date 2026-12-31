import GeneralDeltaIP.FiberCode.Call
import GeneralDeltaIP.Pinning.Step

/-! # Compiling one pin with a single threshold call -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.PinCode

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω Ξ : Type} {E : Env Ξ} {n : Ξ → ℕ}

/-- Select the endpoint before overwriting either vector. -/
theorem pinAt {I : ∀ i, Box (n i)} {j : ∀ i, Fin (n i)} {b : Ξ → Bool}
    (arg : SP E (fun i ↦ (I i).input)) (index : SP E (fun i ↦ .idx (j i).val))
    (bit : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ ((I i).pinAt (j i) (b i)).input) := by
  have high : SP E (fun i ↦ .bit (decide (b i = true))) := bit.congr fun _ ↦ by simp
  let a := fun i ↦ if b i then (I i).upper (j i) else (I i).lower (j i)
  have endpoint : SP E (fun i ↦ .rat (a i)) :=
    (high.iteQ (arg.snd.entry index) (arg.fst.entry index)).congr fun i ↦ by
      unfold a
      split <;> rfl
  exact (Run.update (v := fun i ↦ (I i).lower) (e := fun _ z ↦ .rat z) (a := a)
    arg.fst index endpoint).both
      (Run.update (v := fun i ↦ (I i).upper) (e := fun _ z ↦ .rat z) (a := a)
        arg.snd index endpoint)

variable {J : Ω → Task} {src : Ξ → Value}

/-- The threshold already includes the increment. The cost and threshold
are reused unchanged for the trial box. -/
theorem step (h : DecisionCode J) (π : Ξ → Ω)
    {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ} {T : Ξ → ℤ}
    {j : ∀ i, Fin (J (π i)).n}
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (T i)))
    (index : Binary src (fun i ↦ .idx (j i).val)) :
    Binary src (fun i ↦ ((I i).pinAt (j i)
      ((J (π i)).answer ((I i).pinAt (j i) false) (c i) (T i))).input) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst.fst
  have current := arg.fst.snd.fst.pair index
  have trial := Binary.map seed current fun D g ↦
    pinAt (I := I) (j := j) g.fst g.snd (Run.no D)
  have reply := h.call π (I := fun i ↦ (I i).pinAt (j i) false) (c := c) (V := T)
    ((arg.fst.fst.pair (trial.pair arg.fst.snd.snd)).pair arg.snd)
  exact Binary.map seed (current.pair reply) fun _ g ↦
    pinAt (I := I) (j := j) g.fst.fst g.fst.snd g.snd

end GroupOptimization.GeneralDeltaIP.Gain.PinCode
