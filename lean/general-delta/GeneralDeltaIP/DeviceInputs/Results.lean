import GeneralDeltaIP.DeviceInputs.Basic
import GeneralDeltaIP.DeviceRecord.Results
import GeneralDeltaIP.DeviceDetect.Results
import GeneralDeltaIP.DeviceInputShape.Results

/-! # Computing an exact list of readings for a product of input relations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {I E M C : Type} {t : E → C} {u : I → C} {s : M → C}
    {R : Relations.Rel E I} {g : M → Form I} {f : Bits E →ₗ[ZMod 2] Bits M}
    {i : C} {x : Bits E} {v : Bits (E ⊕ I)} {a : Form I}

theorem recordForms : RecordForms := recordForms_of_parts detection

theorem Inputs.image (h : Inputs t u R)
    (eq : ∀ v ∈ R, f (phys E I v) = LinearMap.pi g (marks E I v)) :
    (R.map (phys E I)).map f = LinearMap.range (LinearMap.pi g) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,(eq v hv).symm⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨v,hv,rfl⟩ := h.choose z
  exact ⟨_,⟨v,hv,rfl⟩,eq v hv⟩

theorem inputList : InputList := by
  intro E I M C _ _ _ _ t u R s g h L
  obtain ⟨f,eq,ker⟩ := recordForms _ _ _ _ _ h L
  have words : equations (R.map (phys E I)) f = dual (fiberZero R) := by
    rw [equations,ker]
  have give (j : M) {x : Bits E} (read : Gives R x (g j)) :
      Reads (R.map (phys E I)) f x j := by
    rintro _ ⟨v,hv,rfl⟩
    rw [eq _ hv,read _ hv,LinearMap.pi_apply]
  refine ⟨f,⟨?_,?_,?_,?_,?_,?_,?_⟩,eq,ker⟩
  · rintro A _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,val,_⟩ := h.mask A hv
    exact ⟨w,hw,val⟩
  · rintro A _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,val,act⟩ := h.mask A hv
    rw [← val,eq _ hw,eq _ hv,act,L.act h]
  · rw [h.image eq]
    exact inputShape u s g h.two (fun j ↦ (L.detected j).1) L.distinct
      (fun j ↦ localForm t u R h _ _ (L.detected j))
  · intro j
    by_contra! off
    refine (L.detected j).1 (LinearMap.ext fun z ↦ ?_)
    obtain ⟨v,hv,rfl⟩ := h.choose z
    have zero := off _ ⟨v,hv,rfl⟩
    rw [eq _ hv] at zero
    exact zero
  · intro i j tag agree
    refine L.distinct i j tag (LinearMap.ext fun z ↦ ?_)
    obtain ⟨v,hv,rfl⟩ := h.choose z
    have same := agree _ ⟨v,hv,rfl⟩
    rw [eq _ hv] at same
    exact same
  · intro j
    obtain ⟨x,hx,sub,read⟩ := (detection R h.full _ _ (L.detected j).1).mp (L.detected j)
    exact ⟨x,words.symm ▸ hx,sub,give j read⟩
  intro i x hx sub
  rw [words] at hx
  obtain ⟨a,read⟩ := givesForm R h.full x hx.1
  by_cases zero : a = 0
  · left
    rintro _ ⟨v,hv,rfl⟩
    rw [read _ hv,zero,LinearMap.zero_apply]
  obtain ⟨j,tag,rfl⟩ := (L.exactList i _).mp
    ((detection R h.full _ _ zero).mpr ⟨x,hx,sub,read⟩)
  exact Or.inr ⟨j,tag,give j read⟩

end GroupOptimization.GeneralDeltaIP.Device
