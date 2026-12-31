import GeneralDeltaIP.FiberCode.Memory
import GeneralDeltaIP.StepCode.Results

/-! # Advancing an admissible state on the integer machine -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Margin

variable {Ω Ξ : Type} {J : Ω → Task} {src : Ξ → Value}

theorem FactorCode.more (h : FactorCode J) (R M : ℕ) (good : ∀ i, (J i).Good R M)
    (π : Ξ → Ω) {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    {V : Ξ → ℤ} {k : Ξ → ℕ} (xs : ∀ i, (J (π i)).Pool (I i) (c i) (k i))
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (list : Binary src (fun i ↦ WordList.encode (xs i).val)) :
    Procedure src (fun i ↦ (J (π i)).Frame (I i) (c i) (V i) (k i + 1)) := by
  have call := h.step R M good π (fun i ↦ (xs i).property.1) arg list
  obtain ⟨v,code,sound⟩ := Procedure.iff_binary.mp call
  let A (i) := (J (π i)).Answer (I i) (c i) (V i)
  let B (i) := {x // Oracles.Stored (J (π i)).fiber (I i) (J (π i)).S (c i) (x :: (xs i).val)}
  refine tagged (A := A) (B := B) (fun _ a ↦ .bit a.val)
    (fun _ b ↦ .integerVector b.val) code ?_ ?_ ?_
  · intro i
    rcases sound i with ⟨b,he,hb⟩ | ⟨x,he,hx⟩
    · exact .inl ⟨⟨b,hb⟩,he⟩
    exact .inr ⟨⟨x,hx⟩,he⟩
  · intro Λ f b hb
    have stop : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst.fst.fst false
    exact ((stop.pull f).pair hb).result fun i ↦ .inl ⟨b i,rfl⟩
  intro Λ f x hx
  have next := WordList.extend (xs := fun i ↦ (xs (f i)).val) (x := fun i ↦ (x i).val)
    (arg.fst.fst.fst.pull f) (list.pull f) hx
  refine next.result fun i ↦ .inr ⟨⟨_,(x i).property,?_⟩,rfl⟩
  rw [List.length_cons,(xs (f i)).property.2]

theorem FactorCode.advance (h : FactorCode J) (R M : ℕ) (good : ∀ i, (J i).Good R M)
    (π : Ξ → Ω) {I : ∀ i, Box (J (π i)).n} {c : ∀ i, Fin (J (π i)).n → ℤ}
    {V : Ξ → ℤ} {k : Ξ → ℕ} {v : Ξ → Value}
    (arg : Binary src (fun i ↦ (J (π i)).test (I i) (c i) (V i)))
    (state : Binary src v)
    (hv : ∀ i, (J (π i)).Frame (I i) (c i) (V i) (k i) (v i)) :
    Procedure src (fun i ↦ (J (π i)).Frame (I i) (c i) (V i) (k i + 1)) := by
  refine tagged (A := fun i ↦ (J (π i)).Answer (I i) (c i) (V i))
    (B := fun i ↦ (J (π i)).Pool (I i) (c i) (k i)) (fun _ b ↦ .bit b.val)
    (fun _ xs ↦ WordList.encode xs.val) state hv ?_ ?_
  · intro Λ f b hb
    have stop : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst.fst.fst false
    exact ((stop.pull f).pair hb).result fun i ↦ .inl ⟨b i,rfl⟩
  exact fun f xs list ↦ h.more R M good (fun i ↦ π (f i)) xs (arg.pull f) list

end GroupOptimization.GeneralDeltaIP.Gain
