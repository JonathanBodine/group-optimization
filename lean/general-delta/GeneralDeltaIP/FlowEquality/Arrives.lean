import GeneralDeltaChallenges.FlowEqualityLoss
import GeneralDeltaIP.FlowEquality.ActiveCut

/-! # Support of the transfer after a deletion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I K : Type} {f : I → Dart V} {X : Finset V} {S : Finset (State V)}
  [Fintype V] [Field K] {x y : State V}

theorem Arrives.toAccess (a : Arrives f S X x) (m : x.1 ∉ X) :
    Access (directed f) S (both X) x := by
  induction a with
  | start h _ => exact .start h (by simpa)
  | step _ e _ ih =>
    exact .step (ih (mem_sdiff.mp e.1).2) e.2.2 (by simpa)

theorem arrived (m : x ∈ S) : Arrives f S X x := .start m (notMem_empty _)

private theorem no_entry (A : Matrix (State V) (State V) K) (unit : IsUnit A.det)
    (R : State V → Prop) (closed : ∀ x y, A x y ≠ 0 → R x → R (mate y))
    (h : R (mate x)) (out : ¬R y) : A⁻¹ x y = 0 := by
  let L : Submodule K (State V → K) := {
    carrier := {v | ∀ z, R z → v z = 0}
    zero_mem' := by intro z _; rfl
    add_mem' := by
      intro a b u v z hz
      simp [u z hz,v z hz]
    smul_mem' := by
      intro c a u z hz
      simp [u z hz] }
  let F : L →ₗ[K] L := {
    toFun := fun v ↦ ⟨A *ᵥ (v.val ∘ mate),by
      intro z hz
      apply sum_eq_zero
      intro i _
      by_cases e : A z i = 0
      · simp [e]
      simp [v.property _ (closed _ _ e hz)]⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      exact mulVec_add _ _ _
    map_smul' := by
      intro a b
      apply Subtype.ext
      exact mulVec_smul _ _ _ }
  have inj : Function.Injective F := by
    intro a b e
    have eq : a.val ∘ mate = b.val ∘ mate :=
      Matrix.mulVec_injective_of_det_ne_zero unit.ne_zero (congrArg Subtype.val e)
    exact Subtype.ext (funext fun z ↦ by simpa [mate_twice] using congrFun eq (mate z))
  have hit : Pi.single y (1:K) ∈ L := by
    intro z hz
    have no : z ≠ y := fun e ↦ out (e ▸ hz)
    simp [no]
  obtain ⟨u,hF⟩ := (LinearMap.injective_iff_surjective.mp inj) ⟨_,hit⟩
  have eq : A *ᵥ (u.val ∘ mate) = Pi.single y 1 := congrArg Subtype.val hF
  have solve := congrArg (A⁻¹ *ᵥ ·) eq
  rw [mulVec_mulVec,A.nonsing_inv_mul unit,one_mulVec] at solve
  simpa [u.property _ h] using (congrFun solve x).symm

variable [Fintype I]

omit [Fintype I] [Fintype V] in
theorem trim_base (f : I → Dart V) (X : Finset V) (c : I ⊕ V → ℂ)
    (base : ∀ v, c (.inr v) = 1) (v) : trim f X c (.inr v) = 1 :=
  base v

omit [Fintype I] in
private theorem trim_step (c : I ⊕ V → ℂ) (e : I ⊕ V) (m : trim f X c e ≠ 0)
    (a : Arrives f S X (leftEnd f e)) : Arrives f S X (mate (rightEnd f e)) := by
  cases e with
  | inr v => exact a
  | inl i =>
    by_cases h : (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X
    · simp [trim,h] at m
    push Not at h
    rw [rightEnd,mate_twice]
    exact .step a ⟨by simp [leftEnd,h.1],by simp [h.2],
      i,Or.inl ⟨rfl,rfl⟩⟩ (notMem_empty _)

theorem trim_reach (c : I ⊕ V → ℂ) (base : ∀ v, c (.inr v) = 1)
    (a : Arrives f S X (mate x)) (nz : inv f (trim f X c) x y ≠ 0) :
    Arrives f S X y := by
  by_contra no
  refine nz (no_entry _ (generic_unit f _ (trim_base f X c base)) _ ?_ a no)
  intro u v hit reached
  rw [generic_eq,adjacency,Matrix.sum_apply] at hit
  obtain ⟨e,_,non⟩ := exists_ne_zero_of_sum_ne_zero hit
  have m : trim f X c e ≠ 0 := by
    intro z
    simp [alt,z] at non
  by_cases h : leftEnd f e = u ∧ rightEnd f e = v
  · obtain ⟨rfl,rfl⟩ := h
    exact trim_step c e m reached
  by_cases r : leftEnd f e = v ∧ rightEnd f e = u
  · obtain ⟨rfl,rfl⟩ := r
    cases e with
    | inr i => exact reached
    | inl i =>
      by_cases t : (f i).tail.1 ∈ X ∨ (f i).head.1 ∈ X
      · simp [trim,t] at m
      push Not at t
      exact .step reached ⟨by simp [rightEnd,mate,t.2],by simp [leftEnd,mate,t.1],
        i,Or.inr ⟨rfl,rfl⟩⟩ (notMem_empty _)
  simp [alt,h,r] at non

end GroupOptimization.GeneralDeltaIP.Flow.Equality
