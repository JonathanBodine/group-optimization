import GeneralDeltaIP.ValueCode.Results
import GeneralDeltaIP.PinCode.Results
import GeneralDeltaIP.StepCode.Calls

/-! # From threshold tests to a certificate of emptiness or a minimizer -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Margin

theorem DecisionCode.search {Ω Ξ : Type} {J : Ω → Task} (h : DecisionCode J) (k : ℕ)
    (π : Ξ → Ω) (I : ∀ i, Box (J (π i)).n) (c : ∀ i, Fin (J (π i)).n → ℤ)
    (hw : ∀ i, (2 * (norm (c i)).natAbs).size ≤ ((J (π i)).n + 2)^k) :
    Procedure (fun i ↦ (J (π i)).query (I i) (c i))
      (fun i ↦ (J (π i)).optimal (I i) (c i)) := by
  let src := fun i ↦ (J (π i)).query (I i) (c i)
  have a : Binary src src := Binary.arg _ _
  have call := h.value k π (I := I) (c := c) hw a
  refine StepCode.dispatch (Y := fun _ ↦ ℤ) (pack := fun _ v ↦ .rat v) call ?_ ?_
  · intro Λ f v value hv
    exact h.pin (fun i ↦ π (f i)) (I := fun i ↦ I (f i)) (c := fun i ↦ c (f i))
      (V := v) ((a.pull f).pair value) (fun i ↦ (hv i).1) fun i ↦ (hv i).2
  intro Λ f empty
  have no : Binary src (fun _ ↦ .bit false) := Act.bool a.fst.fst.fst false
  exact ((no.pair no).pull f).result fun i ↦ .inl ⟨rfl,empty i⟩

theorem searchReduction : SearchReduction := by
  intro Ω J h k
  let X := Σ i : Ω, {p : Box (J i).n × (Fin (J i).n → ℤ) //
    (2 * (norm p.2).natAbs).size ≤ ((J i).n + 2)^k}
  obtain ⟨q,d,e,run⟩ := h.search k (fun i : X ↦ i.1) (fun i ↦ i.2.val.1)
    (fun i ↦ i.2.val.2) (fun i ↦ i.2.property)
  exact ⟨q,d,e,fun i I c hw ↦ run ⟨i,(I,c),hw⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
