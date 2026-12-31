import GeneralDeltaChallenges.SwitchFrames
import GeneralDeltaIP.SwitchDiagonal.Results
import GeneralDeltaIP.GridTransfer.Minor

/-! # Two diagonal choices give arbitrary bipartite vertex potentials -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Replication Subdivision Matrix Binary

theorem diagonalBlock : DiagonalBlock := by
  intro m X Y
  obtain ⟨b,first⟩ := diagonal X
  obtain ⟨c,second⟩ := diagonal Y
  let A := toggle (p := m) (q := m) (fun e ↦ Sum.elim (X e.1) (Y e.2))
    (b ∘ Prod.fst) (c ∘ Prod.snd)
  let potentials (x : Bits (Axis m m)) := Sum.elim
    (fun i ↦ X i ⬝ᵥ (x ∘ Sum.inl) + b i * x (.inl i))
    (fun j ↦ Y j ⬝ᵥ (x ∘ Sum.inr) + c j * x (.inr j))
  have onto : Function.Surjective potentials := by
    intro y
    obtain ⟨u,hu⟩ := first (y ∘ Sum.inl)
    obtain ⟨v,hv⟩ := second (y ∘ Sum.inr)
    refine ⟨Sum.elim u v,?_⟩
    funext e
    cases e with
    | inl i => exact congrFun hu i
    | inr j => exact congrFun hv j
  let D := diff (ZMod 2) (Sum.inl ∘ (Prod.fst : Rect m m → Fin m)) (Sum.inr ∘ Prod.snd)
  have evaluate (x : Bits (Axis m m)) : applyRows A x = D (potentials x) := by
    funext e
    change A e ⬝ᵥ x = potentials x (.inr e.2) - potentials x (.inl e.1)
    have split : Sum.elim (X e.1) (Y e.2) ⬝ᵥ x =
        X e.1 ⬝ᵥ (x ∘ Sum.inl) + Y e.2 ⬝ᵥ (x ∘ Sum.inr) := by
      rw [dotProduct,Fintype.sum_sum_type]
      rfl
    have sub : ∀ a b : ZMod 2, a - b = b + a := by decide
    simp only [A,toggle,add_dotProduct,single_dotProduct,split,Function.comp_apply,
      potentials,Sum.elim_inl,Sum.elim_inr,sub]
    abel
  have eq : copies (frame A) Sum.inr = Bipartite m := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨potentials x,(evaluate x).symm⟩
    rintro ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := onto v
    exact ⟨_,⟨x,rfl⟩,evaluate x⟩
  refine ⟨b ∘ Prod.fst,c ∘ Prod.snd,?_⟩
  rw [← eq]
  exact Minor.refl.has.read_inj Sum.inr_injective

end GroupOptimization.GeneralDeltaIP.Switch
