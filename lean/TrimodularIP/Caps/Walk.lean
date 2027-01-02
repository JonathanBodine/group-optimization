import TrimodularIP.Caps.FirstTie

/-! # Propagating a property across changes of lift selection

This is a finite descent version of the generic path argument. At a
minimum among selections with the property, the first tie in the direction
of the target cost would improve that minimum unless it is already global.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {i j k : ι} {p : τ → ι} {c P : Form n} {a b : τ} {v : τ → Fin n → ℝ}


variable [Fintype τ]

theorem walkMin (h : LocalData D F γ I) (hg : Generic D c) (hu : Selected D I p u c)
    (Good : (τ → Fin n → ℝ) → Prop) (start : Good u)
    (disjoint : ∀ w f, Generic D f → Selected D I p w f → Good w → Separate D w)
    (propagate : ∀ w z f, Generic D f → Selected D I p z f → Good w →
      ∀ t, (∀ s, s ≠ t → z s = w s) → Good z)
    (hf : Free D I P) :
    ∃ v, Good v ∧ Selected D I p v P := by
  let U := {v | Good v ∧ ∃ f, Generic D f ∧ Selected D I p v f}
  have hfin : U.Finite := by
    let B := ⋃ t, Lifts D I (p t)
    have hB : B.Finite := Set.finite_iUnion fun t ↦ (finite_lifts h _).image realVec
    let _ := hB.fintype
    let out : (τ → B) → τ → Fin n → ℝ := fun x t ↦ (x t).val
    apply (Set.finite_range out).subset
    rintro w ⟨_,_,_,hw⟩
    exact ⟨fun t ↦ ⟨w t,Set.mem_iUnion.mpr ⟨t,hw.1.lifts t⟩⟩,rfl⟩
  obtain ⟨w,⟨hw,f,hfg,hfw⟩,hmin⟩ := Set.exists_min_image U
    (fun z ↦ ∑ t, P (z t)) hfin ⟨u,start,c,hg,hu⟩
  refine ⟨w,hw,hfw.1,hf,fun t ↦ ?_⟩
  apply (lift_lower h (hfw.1.inside t) hf).mpr
  intro q hq
  by_contra! hn
  have he : (candidates D I p w P).Nonempty :=
    ⟨_,t,_,⟨q,hq,rfl⟩,sub_pos.mpr hn,rfl⟩
  obtain ⟨g,hgf,b,y,hy,hlt,hlo,heq⟩ := firstTie h hfg hfw (disjoint _ _ hfg hfw hw) hf he
  obtain ⟨r,hrg,hrf,href,hpin⟩ := prescribeLift h hgf (hfw.1.inside b) hy hlo
  obtain ⟨z,hz⟩ := selectLifts h hfw.1.inside hfw.1.distinct hrf
  have hfix (s : τ) (hs : s ≠ b) := heq s hs (z s) (hz.1.lifts s)
    (href _ (hz.1.inside s) _ (hz.1.lifts s) (hz.2.2 s))
  have hy' := hpin _ (hz.1.lifts b) (hz.2.2 b)
  have hlt' : P (z b) < P (w b) := by rwa [hy']
  apply (hmin z ⟨propagate w z r hrg hz hw b hfix,r,hrg,hz⟩).not_gt
  refine sum_lt_sum (fun s _ ↦ ?_) ⟨b,mem_univ _,hlt'⟩
  by_cases hs : s = b
  · exact hs.symm ▸ hlt'.le
  rw [hfix s hs]

theorem walk (h : LocalData D F γ I) (hg : Generic D c) (hu : Selected D I p u c)
    (Good : (τ → Fin n → ℝ) → Prop) (start : Good u)
    (disjoint : ∀ w f, Generic D f → Selected D I p w f → Good w → Separate D w)
    (propagate : ∀ w z f, Generic D f → Selected D I p z f → Good w →
      ∀ t, (∀ s, s ≠ t → z s = w s) → Good z)
    (hg' : Generic D P) (hv : Selected D I p v P) : Good v := by
  obtain ⟨w,hw,hsel⟩ := walkMin h hg hu Good start disjoint propagate hv.2.1
  have he : w = v := funext fun t ↦ genericUnique h hg'
    ⟨hsel.1.lifts t,hsel.2.2 t⟩ ⟨hv.1.lifts t,hv.2.2 t⟩
  exact he ▸ hw

end GroupOptimization.TrimodularIP.Caps
