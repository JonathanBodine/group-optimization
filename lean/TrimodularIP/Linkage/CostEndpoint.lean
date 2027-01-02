import TrimodularIP.Linkage.ComparisonCone
import TrimodularIP.Linkage.GenericMinimum

/-! # Tie-free refinements at the ends of a path of lift selections -/
noncomputable section
namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {P : Form n} {p : τ → ι} {u : τ → Fin n → ℝ}

/-- First break ties away from the prescribed generic minima, then
use the resulting cost to refine the original objective. -/
theorem Simultaneous.endpoint (hu : Simultaneous D I p u P) (h : LocalData D F γ I) :
    ∃ a, Generic D a ∧ PositiveOnE D I a ∧
      (∀ x ∈ liftTieSet D I h, a x ≠ 0) ∧
      PreservesOrder (liftTieSet D I h) P a ∧ Selected D I p u a := by
  obtain ⟨hs,c,gc,hc⟩ := hu
  let W := liftTieSet D I h
  have pc : PositiveOnE D I c := by
    intro y hy hn
    have hz : (0 : Fin n → ℝ) ∈ fiber D I ∅ := by simp [fiber,bit]
    exact (hc.2.1 y hy).lt_of_ne (fun he ↦ hn (gc.uniqueMinimum hz hy
      (fun z h' ↦ by rw [map_zero];exact hc.2.1 z h') (by rw [map_zero]; exact he)))
  obtain ⟨b,gb,pb,hb⟩ := positive_generic_avoiding h.rows gc pc W
  obtain ⟨s,_,gd,pd,hd,oc,_⟩ := strictPerturb hc.2.1 gb pb W W hb
  let d := c + s • b
  have fd : Free D I d := by
    intro z hz
    by_cases e : z = 0
    · rw [e,map_zero]
    exact (pd z hz e).le
  have sel : Selected D I p u d := by
    refine ⟨hc.1,fd,fun i ↦ ?_⟩
    have hi := hc.1.inside i
    obtain ⟨x,hx⟩ := best_exists h fd hi
    have hx' := PreservesOrder.refines (h := h) oc hc.2.1 _ hi x hx
    have e := gc.uniqueMinimum ((hc.best i).mem h) (hx.mem h) (hc.2.2 i)
      ((hc.2.2 i x (hx.mem h)).antisymm (hx'.2 _ ((hc.best i).mem h)))
    simpa only [e] using hx.2
  obtain ⟨t,ht,ga,pa,ha,op,_⟩ := strictPerturb hs.2.1 gd pd W W hd
  refine ⟨_,ga,pa,fun x hx ↦ ha x hx ?_,op,hs.1,?_,?_⟩
  · obtain ⟨i,_,y,_,z,_,hn,rfl⟩ := (mem_liftTieSet h).mp hx
    exact sub_ne_zero.mpr hn
  · intro y hy
    exact add_nonneg (hs.2.1 y hy) (mul_nonneg ht.le (fd y hy))
  intro i y hy
  exact add_le_add (hs.2.2 i y hy) (mul_le_mul_of_nonneg_left (sel.2.2 i y hy) ht.le)

end GroupOptimization.TrimodularIP.Linkage
