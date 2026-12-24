import TrimodularChallenges.Recoloring
import TrimodularIP.RepresentativeCode.Input

/-! # Both clauses of Proposition 4.7 from the switch and machine theorems -/

noncomputable section
namespace GroupOptimization.TrimodularIP

open Matrix Circuits Representatives GroupSFM.Machine Polyhedra IP GroupConstrainedIP
open scoped Classical

namespace Recoloring

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {I : Finset ι}
  {p : ℕ} {r : ι → ℤ} {b : ι → ℝ} {δ β : ℝ}

/-- A valid coloring gives a character row for the proof, so the public
conditions can use lifts without taking a character as additional data. -/
theorem Conditions.problem (H : Conditions V I p r b δ β) :
    ∃ h, ColoringProblem V I p r h (offSupport r) (row b) δ β := by
  have unit : Sites.UnitSpace V := by
    obtain ⟨_,T,ht,he⟩ := H.tu
    rw [← he]
    exact .of_null ht
  have s : ColoringSetup V I p r :=
    ⟨unit,H.modulus,H.external,H.bound,H.positive,H.neutral⟩
  obtain ⟨c,hc⟩ := s.exists_valid
  obtain ⟨G,hg,_⟩ := colorForms s hc
  let a : Fin p := ⟨0,s.pos⟩
  have hd := hg.congr a
  have hideEq (v : ι → ℤ) : hide (I : Set ι) v =
      (fun i ↦ if i ∈ (I : Set ι) then 0 else v i) := by
    ext i
    by_cases hi : i ∈ (I : Set ι) <;> simp [hi]
  refine ⟨G a,⟨s,?_,hd,?_,⟨?_,?_,H.pos,H.gap⟩⟩⟩
  · intro q hq
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : q i = 0
    · exact mul_eq_zero_of_right _ hi
    have hm : i ∈ offSupport r := (mem_inside.mp hq).2
      (show realVec q i ≠ 0 by simpa using hi)
    exact mul_eq_zero_of_left (Finset.mem_filter.mp hm).2 _
  · intro i hi
    obtain ⟨q,hq,v,hv,rfl,hne⟩ := H.working i hi
    have hdiv := (hd v hv).dvd_iff
    rw [hideEq] at hdiv
    exact ⟨_,hq,fun he ↦ hne (hdiv.mp he)⟩
  · intro x _ hx
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (H.nonneg i) (hx i)
  · intro q hq hn he
    obtain ⟨v,hv,eq⟩ := latticeLift unit (mem_inside.mp hq.elementary.mem).1
    refine H.pays q hq hn ⟨v,hv,(hideEq v).symm.trans eq,fun h ↦ he ?_⟩
    rw [← eq]
    exact (hd v hv).dvd_iff.mpr h

theorem forms_of_colorForms {c : ι → Fin p} {G : Fin p → ι → ℤ}
    (h : ColorForms V I r c G) : Forms V I r c G :=
  fun a ↦ ⟨(h a).exterior,(h a).eq⟩

theorem path_of_recolors {c d : ι → Fin p} {k : ℕ}
    (h : Recolors V I k c d) : Path V I k c d := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step h ih

end Recoloring

open Recoloring RepresentativeCode GroupConstrainedIP.Certificates

theorem colorFormErrors : ColorFormErrors := by
  constructor
  · intro ι _ V I p b δ β H
    obtain ⟨h,P⟩ := H.problem
    obtain ⟨c,G,hc,hg,hz⟩ := P.switches
    refine ⟨c,G,hc,forms_of_colorForms hg,fun q hq hn hl ↦ hz q ⟨?_,hn,hl⟩⟩
    have he : inside (project V I) (offSupport (0 : ι → ℤ)) = project V I := by
      ext x
      simp [mem_inside,offSupport]
    rw [he]
    exact hq
  obtain ⟨program,s,t,run⟩ := timedSwitch
  refine ⟨program,s,t,fun {_ _ _} A I r hp ↦
    if hs : ColoringSetup (RepresentativeCode.image A) I _ r then Toolkit.initial hs
    else fun _ ↦ ⟨0,hp⟩,?_⟩
  intro m n p B I r cost box threshold β d A V U S b x δ input H hx hn
  obtain ⟨h,P⟩ := H.problem
  have hx' : realVec (clearVec box) ∈ U := by
    rw [Toolkit.clear_real]
    exact U.smul_mem _ hx
  have hn' : 0 ≤ clearVec box := by
    have hp : 0 < (factor box : ℝ) := by exact_mod_cast positive box
    have hnn : 0 ≤ realVec (clearVec box) := by
      rw [Toolkit.clear_real]
      exact smul_nonneg hp.le hn
    intro i
    simpa using hnn i
  have prices : ∀ y ∈ U, 0 ≤ y → 0 ≤ b ⬝ᵥ y :=
    fun y _ hy ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (H.nonneg i) (hy i)
  let J : Job := ⟨m,n,p,d,A,I,S,r,h,cost.val,threshold.val 0,β,clearVec box,P,prices,hn',hx'⟩
  let R : SwitchInput := ⟨J,B,cost,threshold,box,rfl,rfl,rfl,rfl⟩
  obtain ⟨time,out,he,hcalls,ht,hbits,c,ho,hs,hc,hg,⟨k,hk,hpath⟩,hz⟩ := run R
  refine ⟨time,out,he,hcalls,ht,hbits,?_⟩
  dsimp only
  rw [dite_eq_left (show ColoringSetup (RepresentativeCode.image A) I p r from P.toColoringSetup)]
  refine ⟨c,J.G c,ho,hs,hc,forms_of_colorForms hg,⟨k,hk,path_of_recolors hpath⟩,?_⟩
  have heq : Sᶜ = SwitchInput.omitted S := by ext; simp [SwitchInput.omitted]
  rw [heq]
  exact hz

end GroupOptimization.TrimodularIP
