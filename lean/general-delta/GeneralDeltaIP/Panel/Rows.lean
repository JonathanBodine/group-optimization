import GeneralDeltaChallenges.Panel
import GeneralDeltaIP.Trace.Generators
import GeneralDeltaIP.Saturation.Basis

/-! # Lifting binary rows through a change of exterior -/

namespace GroupOptimization.GeneralDeltaIP

open Matrix Saturation

variable {X Y : Type}

theorem OddLift.mem {v : X → ℚ} {u : X → ZMod 2} (h : OddLift v u)
    {L : Submodule ℚ (X → ℚ)} (hv : v ∈ L) : u ∈ modTwo L := by
  obtain ⟨d,_,z,hz,he⟩ := h
  exact mem_modTwo.mpr ⟨z,(funext hz).symm ▸ L.smul_mem (d : ℚ) hv,funext he⟩

theorem OddLift.read {v : X → ℚ} {u : X → ZMod 2} (h : OddLift v u) (f : Y → X) :
    OddLift (v ∘ f) (u ∘ f) := by
  obtain ⟨d,hd,z,hz,he⟩ := h
  exact ⟨d,hd,z ∘ f,fun i ↦ hz (f i),fun i ↦ he (f i)⟩

/-- A common odd multiplier keeps both binary words unchanged. -/
theorem OddLift.concat {v : X → ℚ} {u : X → ZMod 2} {w : Y → ℚ} {b : Y → ZMod 2}
    (hx : OddLift v u) (hy : OddLift w b) : OddLift (Sum.elim v w) (Sum.elim u b) := by
  obtain ⟨d,hd,z,hz,he⟩ := hx
  obtain ⟨e,he',a,ha,hb⟩ := hy
  refine ⟨d*e,by simp [hd,he'],Sum.elim (fun i ↦ e * z i) (fun j ↦ d * a j),?_,?_⟩
  · rintro (i|j)
    · simp [hz]
      ring
    · simp [ha,mul_assoc]
  · rintro (i|j) <;> simp [he',hd,he,hb]

namespace Panel

open Binary Trace Display Module

variable {t : ℕ} (P : Panel X t) (Q : Panel Y t)

theorem private_left {x} (hx : x ∈ space P.A) :
    Sum.elim x (0 : Y → ℚ) ∈ P.join Q := by
  let f := (joinWords ℚ X Y).comp (LinearMap.inl ℚ (X → ℚ) (Y → ℚ))
  suffices space P.A ≤ (P.join Q).comap f from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨Sum.inl i,by funext j; cases j <;> rfl⟩

theorem private_right {y} (hy : y ∈ space Q.A) :
    Sum.elim (0 : X → ℚ) y ∈ P.join Q := by
  let f := (joinWords ℚ X Y).comp (LinearMap.inr ℚ (X → ℚ) (Y → ℚ))
  suffices space Q.A ≤ (P.join Q).comap f from this hy
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨Sum.inr (Sum.inr i),by funext j; cases j <;> rfl⟩

theorem shared_row (i : Fin t) : Sum.elim (P.B.row i) (Q.B.row i) ∈ P.join Q :=
  Submodule.subset_span ⟨Sum.inr (Sum.inl i),by funext j; cases j <;> rfl⟩

theorem glue_le_modTwo : Trace.glue P.side Q.side ≤ modTwo (P.join Q) := by
  apply glue_le_of_generators
  · intro x hx
    rw [P.section_eq] at hx
    obtain ⟨z,hz,rfl⟩ := mem_modTwo.mp hx
    refine mem_modTwo.mpr ⟨Sum.elim z 0,?_,by funext j; cases j <;> simp⟩
    convert P.private_left Q hz using 1
    funext j
    cases j <;> simp
  · intro y hy
    rw [Q.section_eq] at hy
    obtain ⟨z,hz,rfl⟩ := mem_modTwo.mp hy
    refine mem_modTwo.mpr ⟨Sum.elim 0 z,?_,by funext j; cases j <;> simp⟩
    convert P.private_right Q hz using 1
    funext j
    cases j <;> simp
  · intro i
    obtain ⟨x,hx,ht,hv⟩ := P.shared i
    obtain ⟨y,hy,hs,hw⟩ := Q.shared i
    exact ⟨_,(hv.concat hw).mem (P.shared_row Q i),
      mem_glue_elim.mpr ⟨hx,hy,ht.trans hs.symm⟩,ht⟩

end Panel

end GroupOptimization.GeneralDeltaIP
