import GeneralDeltaChallenges.CliqueRelease
import GeneralDeltaIP.CliqueRead.Basic

/-! # Independent pins impose no restriction on the two potentials -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Binary Matrix Function
open scoped Classical

theorem tracePins : TracePins := by
  intro E M _ _ k U A J f g duality indep
  let h : Bits E →ₗ[ZMod 2] Bits (M ⊕ Fin k) :=
    { toFun := fun x ↦ Sum.elim (f x) (g x)
      map_add' := fun x y ↦ by funext i; cases i <;> simp
      map_smul' := fun a x ↦ by funext i; cases i <;> simp }
  have joint : dual U = A ⊓ LinearMap.ker h := by
    rw [duality]
    ext z
    simp only [Submodule.mem_inf,LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨hz,hf⟩,hg⟩
      exact ⟨hz,by funext i; cases i <;> simp [h,hf,hg]⟩
    · rintro ⟨hz,zero⟩
      exact ⟨⟨hz,funext fun i ↦ congrFun zero (.inl i)⟩,
        funext fun i ↦ congrFun zero (.inr i)⟩
  obtain ⟨read,realize⟩ := readPins A U J h joint
  constructor
  · intro x hx
    obtain ⟨y,_,eq⟩ := read x hx
    refine ⟨y ∘ Sum.inl,y ∘ Sum.inr,?_⟩
    intro z hz
    rw [eq z hz,dotProduct,Fintype.sum_sum_type]
    rfl
  intro p u
  have allowed : Sum.elim p u ∈ dual (pinTrace A J h) := by
    apply mem_dual.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hz
    rw [indep z mem sub,map_zero,zero_dotProduct]
  obtain ⟨x,hx,eq⟩ := realize _ allowed
  refine ⟨x,hx,?_⟩
  intro z hz
  rw [eq z hz,dotProduct,Fintype.sum_sum_type]
  rfl

end GroupOptimization.GeneralDeltaIP.Clique
