import GeneralDeltaChallenges.PortAttain
import GeneralDeltaIP.PortDetection.Results
import GeneralDeltaIP.PortRigidity.Vary

/-! # All three directions occur on normalized atoms -/

namespace GroupOptimization.GeneralDeltaIP.PortSign

theorem bothActive : BothActive := by
  rintro ι _ K f g lk ⟨u,hu,nu⟩ ⟨v,hv,nv⟩
  have lt : K ⊓ LinearMap.ker f < K :=
    lt_of_le_not_ge inf_le_left fun le ↦ nu (le hu).2
  by_contra! no
  have le : K ≤ LinearMap.ker g := by
    apply detection lk lt
    intro x hx out
    exact no x hx fun zero ↦ out ⟨hx.1,zero⟩
  exact nv (le hv)

private theorem agree {ι : Type} {K : Submodule ℚ (ι → ℚ)}
    {f g : Form ι} {x : ι → ℚ} (tri : triangle K f g) (hx : atom K x)
    (nf : f x ≠ 0) (ng : g x ≠ 0) : f x = g x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx.2.1
  have a := (tri.1 x hx i hi).resolve_left nf
  have b := (tri.2.1 x hx i hi).resolve_left ng
  rcases abs_eq_abs.mp (a.trans b.symm) with eq | eq
  · exact eq
  rcases tri.2.2 x hx i hi with c | c
  · exact sub_eq_zero.mp c
  have d : |f x - g x| = |f x| := c.trans a.symm
  exfalso
  apply nf
  rcases abs_eq_abs.mp d with h | h <;> linarith

theorem directions : Directions := by
  intro ι _ K f g tri x hx i hi
  by_cases nf : f x = 0
  · by_cases ng : g x = 0
    · exact Or.inl ⟨nf,ng⟩
    exact Or.inr ⟨1,g x,(tri.2.1 x hx i hi).resolve_left ng,by simp [nf,named]⟩
  have hf := (tri.1 x hx i hi).resolve_left nf
  by_cases ng : g x = 0
  · exact Or.inr ⟨0,f x,hf,by simp [ng,named]⟩
  exact Or.inr ⟨2,f x,hf,by simp [named,agree tri hx nf ng]⟩

theorem attain : Attain := by
  intro ι _ K f g lk tri af ag ad j
  fin_cases j
  · obtain ⟨x,hx,nf,nd⟩ := bothActive lk af ad
    have z : g x = 0 := by_contra fun ng ↦ nd (sub_eq_zero.mpr (agree tri hx nf ng))
    exact ⟨_,hx.scale (inv_ne_zero nf),by simp [named,z,nf]⟩
  · obtain ⟨x,hx,ng,nd⟩ := bothActive lk ag ad
    have z : f x = 0 := by_contra fun nf ↦ nd (sub_eq_zero.mpr (agree tri hx nf ng))
    exact ⟨_,hx.scale (inv_ne_zero ng),by simp [named,z,ng]⟩
  obtain ⟨x,hx,nf,ng⟩ := bothActive lk af ag
  exact ⟨_,hx.scale (inv_ne_zero ng),by simp [named,agree tri hx nf ng,ng]⟩

end GroupOptimization.GeneralDeltaIP.PortSign
