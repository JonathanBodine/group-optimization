import GeneralDeltaChallenges.AstraWalksCone
import GeneralDeltaIP.AstraWalks.Dual
import GeneralDeltaIP.FlowCone.Results
import GeneralDeltaIP.FlowCone.Parity

/-! # The cone of changes over the reals -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone
open scoped Classical

variable {V I : Type} [Fintype I] (f : I → Dart V)

private abbrev Tests := I ⊕ V ⊕ V ⊕ {p : Finset V × I // crosses p.1 (f p.2)}

private def row : Tests f → I → ℤ
  | .inl e, i => if i = e then 1 else 0
  | .inr (.inl v), i => Values f i v
  | .inr (.inr (.inl v)), i => - Values f i v
  | .inr (.inr (.inr p)), i =>
    (if crosses p.val.1 (f i) then 1 else 0) - (if i = p.val.2 then 2 else 0)

private theorem intRows (x : I → ℤ) :
    Feasible f x ↔ ∀ j, 0 ≤ row f j ⬝ᵥ x := by
  constructor
  · rintro ⟨nn,h,c⟩ (i|v|v|⟨⟨S,e⟩,he⟩)
    · simpa [row,dotProduct,ite_mul] using nn i
    · simpa [row,dotProduct,flux_apply,mul_comm] using
        (show 0 ≤ flux f x v by simp [h])
    · simpa [row,dotProduct,mul_comm,flux_apply] using
        (show flux f x v ≤ 0 by simp [h])
    · simpa [row,dotProduct,ite_mul,sub_mul,sum_sub_distrib,load] using sub_nonneg.mpr (c S e he)
  intro h
  constructor
  · intro i
    simpa [row,dotProduct,ite_mul] using h (.inl i)
  · ext v
    apply le_antisymm
    · simpa [row,dotProduct,mul_comm,flux_apply] using h (.inr (.inr (.inl v)))
    · simpa [row,dotProduct,mul_comm,flux_apply] using h (.inr (.inl v))
  · intro S e he
    simpa [row,dotProduct,ite_mul,sub_mul,sum_sub_distrib,load] using
      h (.inr (.inr (.inr ⟨(S,e),he⟩)))

private theorem realRows (z : I → ℝ) :
    RealCuts f z ↔ ∀ j, 0 ≤ ∑ i, (row f j i : ℝ) * z i := by
  constructor
  · rintro ⟨nn,h,c⟩ (i|v|v|⟨⟨S,e⟩,he⟩)
    · simpa [row,ite_mul] using nn i
    · simpa [row,balance] using (show 0 ≤ balance f z v by simp [h])
    · simpa [row,balance] using (show balance f z v ≤ 0 by simp [h])
    · simpa [row,ite_mul,sub_mul,sum_sub_distrib] using sub_nonneg.mpr (c S e he)
  intro h
  refine ⟨fun i ↦ ?_,?_,fun S e he ↦ ?_⟩
  · simpa [row,ite_mul] using h (.inl i)
  · ext v
    apply le_antisymm
    · simpa [row,balance] using h (.inr (.inr (.inl v)))
    · simpa [row,balance] using h (.inr (.inl v))
  · simpa [row,ite_mul,sub_mul,sum_sub_distrib] using h (.inr (.inr (.inr ⟨(S,e),he⟩)))

theorem changesCone : ChangesCone := by
  intro V I _ _ f z
  constructor
  · intro h
    refine real_generators (row f) (fun x : Change f ↦ indic x.val) z
      ((realRows f z).mp h) h.1 (by intros; unfold indic; split <;> simp) ?_
    intro c x hx hc
    apply cutCone f x c ((intRows f x).mpr hx)
    intro y _ bits flow
    let S := univ.filter fun i ↦ y i = 1
    have eq : y = indic S := by
      ext i
      rcases bits i with e|e <;> simp [indic,S,e]
    rw [eq] at flow ⊢
    exact hc ⟨S,flow⟩
  rintro ⟨w,hw,hz⟩
  apply (realRows f z).mpr
  intro j
  simp_rw [hz,mul_sum]
  rw [sum_comm]
  refine sum_nonneg fun x _ ↦ ?_
  simp_rw [mul_left_comm _ (w x),← mul_sum]
  apply mul_nonneg (hw x)
  have valid := binaryValid f (indic x.val) (fun i ↦ by unfold indic; split <;> simp) x.property
  have h := (intRows f _).mp valid j
  unfold dotProduct at h
  exact_mod_cast h

end GroupOptimization.GeneralDeltaIP.AstraWalks
