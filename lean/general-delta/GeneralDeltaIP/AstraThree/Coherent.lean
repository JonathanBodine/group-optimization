import GeneralDeltaIP.AstraThree.Deposit
import GeneralDeltaIP.Paper6.ArityDenseResults

/-! # Theorem 11.3. Coherent dense input after projecting onto the retained sites. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

variable {n : ℕ} (F : Frame n)

theorem project_terminal {b v} (h : v ∈ F.terminals b) :
    ∃ a : Site (verts F).card, v ∘ vr F = sign (Dense.flag (block F b).positive a) := by
  rcases h with h|⟨j,_,rfl⟩
  · subst v
    exact ⟨Fin.last _,by ext; simp [Dense.flag,sign]⟩
  by_cases hj : j ∈ Set.range (vr F)
  · obtain ⟨i,rfl⟩ := hj
    refine ⟨i.castSucc,?_⟩
    ext l
    by_cases e : l = i
    · subst l
      by_cases g : vr F i ∈ F.neg b <;>
        simp [Dense.flag,sign,Gain.Reading.unit,Frame.site,Frame.signs,block,g,Stable.Box.act]
    simp [Dense.flag,sign,Gain.Reading.unit,Frame.site,e, (vr F).injective.ne e]
  refine ⟨Fin.last _,?_⟩
  ext l
  have e : vr F l ≠ j := fun eq ↦ hj ⟨_,eq⟩
  simp [Dense.flag,sign,Frame.site,e]

theorem coherent (h : Coupled F) (b) : (block F b).Coherent := by
  refine ⟨h.tu.submatrix _ _,?_⟩
  rintro x hx ⟨j,one⟩
  obtain ⟨s,hs,u,hu,v,hv,e⟩ := h.emit _ (lift_atom F (b := b) hx)
    ((inside F b x j).trans one)
  have eq := (h.partition _).unique hs (col_mem F b j)
  subst s
  obtain ⟨k,hk⟩ := project_terminal F hu
  obtain ⟨l,hl⟩ := project_terminal F hv
  refine ⟨k,l,?_⟩
  ext i
  have d := congrFun e (vr F i)
  change overQ F.P (vr F i) ⬝ᵥ pad F b x = _ at d
  rw [local_dot] at d
  rw [link,← hk,← hl]
  exact d

theorem ready (h : Coupled F) : (panel F).Ready := by
  have full := full_panel F h
  unfold panel at full ⊢
  rw [Dense.original] at full
  exact (denseInput.2 (block F) _ (coherent F h) (fun i : Empty ↦ i.elim) full).2

end GroupOptimization.GeneralDeltaIP.Astra.Three
