import GeneralDeltaIP.AstraDisk.Puncture
import GeneralDeltaIP.AstraDisk.Simplify
import GeneralDeltaIP.AstraDisk.Advance

/-! # Polygonal connection in general position -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z w : Plane} {A B C D : Set Plane} {S : Set (Plane × Plane)} {O : Set Sphere}

def spread (D F : Set Plane) :=
  {x | ∃ U : Set Plane, IsOpen U ∧ Convex ℝ U ∧ U ⊆ D ∧ x ∈ U ∧ (U ∩ F).Nonempty}

lemma spread_open (D F : Set Plane) : IsOpen (spread D F) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U,ho,cv,sub,hx,hit⟩
  exact ⟨U,fun _ h ↦ ⟨U,ho,cv,sub,h,hit⟩,ho,hx⟩

lemma spread_self (ho : IsOpen D) (hx : x ∈ D) (hf : x ∈ A) : x ∈ spread D A := by
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp ho _ hx
  exact ⟨ball x r,isOpen_ball,convex_ball x r,sub,mem_ball_self pos,x,mem_ball_self pos,hf⟩

lemma reach_open (ho : IsOpen D) (hc : IsPreconnected D) (hs : S.Finite)
    (hx : x ∈ D) (hy : y ∈ D) (mx : x ∉ carrier S) (my : y ∉ carrier S) :
    Reach S D x y := by
  let R := {p | Reach S D x p}
  let T := (carrier S ∪ R)ᶜ
  have cover : D ⊆ spread D R ∪ spread D T := by
    intro p hp
    obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp ho _ hp
    obtain ⟨z,hz,off⟩ := avoidCarrier hs isOpen_ball (show (ball p r).Nonempty from
      ⟨_,mem_ball_self pos⟩)
    by_cases h : z ∈ R
    · exact Or.inl ⟨_,isOpen_ball,convex_ball _ _,sub,mem_ball_self pos,z,hz,h⟩
    exact Or.inr ⟨_,isOpen_ball,convex_ball _ _,sub,mem_ball_self pos,z,hz,
      fun e ↦ h (e.resolve_left off)⟩
  have sep : Disjoint (spread D R) (spread D T) := by
    apply disjoint_left.mpr
    rintro p ⟨U,uo,uc,us,up,z,zu,hz⟩ ⟨W,wo,wc,ws,wp,w,ww,hw⟩
    obtain ⟨v,⟨vu,vw⟩,off⟩ := avoidCarrier hs (uo.inter wo) ⟨p,up,wp⟩
    have move := Reach.advance hz hs uo uc us zu vu off
    exact hw (Or.inr (move.advance hs wo wc ws vw ww (fun h ↦ hw (Or.inl h))))
  have atX := spread_self ho hx (show x ∈ R from Reach.start hx mx)
  rcases hc.subset_or_subset (spread_open _ _) (spread_open _ _) sep cover with h|h
  · by_contra no
    have t : y ∈ T := fun e ↦ no (e.resolve_left my)
    exact disjoint_left.mp sep (h hy) (spread_self ho hy t)
  exact (disjoint_left.mp sep atX (h hx)).elim

theorem generalArcs : GeneralArcs := by
  intro O ho hc S hs x y ne hx hy mx my
  obtain ⟨A,sub,B,h,gen⟩ := reach_open (finitePart_open ho) (finitePart_connected ho hc.2)
    hs hx hy mx my
  obtain ⟨C,hc,D,hd,path⟩ := simplifyPaths _ _ _ _ h ne
  exact ⟨C,D,path,image_subset_iff.mpr (hc.trans sub),
    gen.1.subset (inter_subset_inter hc Subset.rfl),gen.2.1.mono_left hc,gen.2.2.mono_left hd⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
