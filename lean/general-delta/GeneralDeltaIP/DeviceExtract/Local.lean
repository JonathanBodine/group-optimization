import GeneralDeltaChallenges.DeviceExtract
import GeneralDeltaIP.DeviceSeparate.Results
import GeneralDeltaIP.DeviceRegular.Basic

/-! # Direct slots and star slots in a common format -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device.Positions

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

variable [Fintype E] [Fintype M]

theorem direct (h : Slots Y f (t ⁻¹' {c}) (Subtype.val : ↥(s ⁻¹' {c}) → M) LinearMap.id) :
    ∃ P l a, Positions t s Y f c P l a := by
  obtain ⟨P,pin,l,inj,sub,away,read⟩ := slots_iff h
  refine ⟨P,l,none,pin,sub,away,inj,fun _ e ↦ by contradiction,?_⟩
  intro y hy w
  rw [read _ hy]
  exact ⟨fun eq j hj ↦ congrFun eq ⟨j,hj⟩,fun eq ↦ funext fun j ↦ eq j.property⟩

omit [Fintype M] in
theorem fromStar {a : Fin 3 → M} (inj : Injective a)
    (full : Set.range a = s ⁻¹' {c}) (ev : ∀ y ∈ Y, parity a (f y) = 0)
    (sub : B ⊆ t ⁻¹' {c}) (h : Slots Y f B a (omitOne id)) :
    ∃ P l a, Positions t s Y f c P l a := by
  obtain ⟨P,pin,l,sep,inB,away,read⟩ := slots_iff h
  let b : Fin 3 → ↥(s ⁻¹' {c}) := fun i ↦ ⟨a i,full ▸ Set.mem_range_self _⟩
  have bij : Bijective b := by
    refine ⟨fun i j eq ↦ inj (congrArg Subtype.val eq),?_⟩
    intro j
    have mem : j.val ∈ Set.range a := full.symm ▸ j.property
    obtain ⟨i,hi⟩ := mem
    exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective b bij
  have range : Set.range (l ∘ e.symm) ⊆ Set.range l := Set.range_comp_subset_range _ _
  refine ⟨P,l ∘ e.symm,some a,pin.trans sub,range.trans (inB.trans sub),away.mono_right range,
    sep.comp e.symm.injective,?_,?_⟩
  · rintro _ ⟨⟩
    exact ⟨inj,full,ev⟩
  intro y hy w
  have eval (i : Fin 3) : decode (some a) w (a i) = omitOne id (w ∘ a) i := by
    change omitOne a w (a i) = _
    rw [omitOne_apply,omitOne_apply,shift_on,show shift id i = 1 from shift_on id i]
    rfl
  have coord (x : Bits E) : x ∘ (l ∘ e.symm) = w ∘ Subtype.val ↔ x ∘ l = w ∘ a := by
    constructor
    · intro eq
      funext i
      have hi := congrFun eq (e i)
      simp only [Function.comp_apply,Equiv.symm_apply_apply] at hi
      exact hi
    intro eq
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact congrFun eq i
  simp only [coord,read _ hy]
  rw [← full]
  constructor
  · rintro eq _ ⟨i,rfl⟩
    exact (eval i).trans (congrFun eq i)
  exact fun eq ↦ funext fun i ↦ (eval i).symm.trans (eq (Set.mem_range_self i))

end GroupOptimization.GeneralDeltaIP.Device.Positions
