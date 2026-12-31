import TrimodularIP.SearchCode.Compose

/-! # Continuing after a tagged answer

Each branch can use the mathematical witness justified by its own tag.
It receives only the encoded payload on the machine.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine TrimodularIP.Margin

theorem tagged {Ω : Type} {src y : Ω → Value} {ok : Ω → Value → Prop}
    {A B : Ω → Type} (left : ∀ i, A i → Value) (right : ∀ i, B i → Value)
    (code : Binary src y)
    (sound : ∀ i, (∃ a : A i, y i = .pair (.bit false) (left i a)) ∨
      (∃ b : B i, y i = .pair (.bit true) (right i b)))
    (neg : ∀ {Ξ : Type} (π : Ξ → Ω) (a : ∀ i, A (π i)),
      Binary (fun i ↦ src (π i)) (fun i ↦ left (π i) (a i)) →
        Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i)))
    (pos : ∀ {Ξ : Type} (π : Ξ → Ω) (b : ∀ i, B (π i)),
      Binary (fun i ↦ src (π i)) (fun i ↦ right (π i) (b i)) →
        Procedure (fun i ↦ src (π i)) (fun i ↦ ok (π i))) :
    Procedure src ok := by
  have aux (i) : ∃ (t : Bool) (z : Value), y i = .pair (.bit t) z ∧
      (t = false → ∃ a, z = left i a) ∧ (t = true → ∃ b, z = right i b) := by
    rcases sound i with ⟨a,h⟩ | ⟨b,h⟩
    · exact ⟨false,_,h,fun _ ↦ ⟨a,rfl⟩,by simp⟩
    exact ⟨true,_,h,by simp,fun _ ↦ ⟨b,rfl⟩⟩
  choose t z he hl hr using aux
  have hy := code.congr he
  refine Procedure.branch (C := fun i ↦ t i = true) (hy.fst.congr fun _ ↦ by simp) ?_ ?_
  · let π := Subtype.val (p := fun i ↦ t i = true)
    choose b hb using fun i ↦ hr (π i) i.property
    exact pos π b ((hy.snd.pull π).congr hb)
  · let π := Subtype.val (p := fun i ↦ ¬ t i = true)
    choose a ha using fun i ↦ hl (π i) (Bool.eq_false_iff.mpr i.property)
    exact neg π a ((hy.snd.pull π).congr ha)

end GroupOptimization.GeneralDeltaIP.Gain
