import GeneralDeltaIP.SignedColor.Results
import GeneralDeltaIP.SignedAnchors.Results
import GeneralDeltaIP.SignedEars.Results

/-! # Every ear of a colored set has the prescribed gain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

variable {V I : Type} {G H : Net V} {A B S T L R U : Set V}
    {x y z u v : V} {a b c : ZMod 2} {w : Cost V} {d e k n : ℕ}

theorem Net.fixed_le (G : Net V) (p : V → ZMod 2) : (G.fixed p).Sub G := fun _ _ _ h ↦ h.1

theorem earColor : EarColor := by
  intro V G D T B p quiet sub colored x y b S ear inside
  obtain ⟨_,zero,fan⟩ := colored
  obtain ⟨path,hx,hy,diff,outer⟩ := ear
  obtain ⟨u,v,a,c,L,R,hu,hv,left,right,lb,rb,dis⟩ := fan x hx y hy diff
  have first : L ∩ S ⊆ {x} := by
    rintro i ⟨h,s⟩
    rcases outer ⟨s,lb h⟩ with m|m
    · exact m
    exact False.elim (Set.disjoint_left.mp dis h
      ((show i = y from m).symm ▸ right.left))
  have last : (L ∪ S) ∩ R ⊆ {y} := by
    rintro i ⟨h|s,r⟩
    · exact False.elim (Set.disjoint_left.mp dis h r)
    rcases outer ⟨s,rb r⟩ with m|m
    · subst i
      exact False.elim (Set.disjoint_left.mp dis left.left r)
    exact m
  have all := (((left.sub (G.fixed_le p)).reverse.merge path first).merge
    (right.sub (G.fixed_le p)) last)
  have sum : a+b+c ≠ 1 := by
    intro h
    rw [h] at all
    exact quiet _ (Set.union_subset (Set.union_subset (lb.trans sub) inside) (rb.trans sub))
      ⟨u,hu,v,hv,all⟩
  rw [left.fixed,right.fixed,zero u hu,zero v hv,add_zero,add_zero] at sum
  exact (by decide : ∀ x y z : ZMod 2, x+y+z ≠ 1 → y = x+z) _ _ _ sum

theorem Anchored.congr {p q : V → ZMod 2} (h : Anchored (G.fixed p) T B)
    (same : Set.EqOn q p B) : Anchored (G.fixed q) T B := by
  intro x hx y hy ne
  obtain ⟨u,v,a,b,L,R,hu,hv,pl,pr,lb,rb,dis⟩ := h x hx y hy ne
  have incl (x) (hx : x ∈ B) (y) (hy : y ∈ B) (c) (edge : (G.fixed p).adj x y c) :
      (G.fixed q).adj x y c := ⟨edge.1,by rw [same hx,same hy,edge.2]⟩
  exact ⟨u,v,a,b,L,R,hu,hv,pl.transfer (fun i h j t ↦ incl i (lb h) j (lb t)),
    pr.transfer (fun i h j t ↦ incl i (rb h) j (rb t)),lb,rb,dis⟩

theorem colored_start (G : Net V) (T : Set V) : Colored G T T 0 := by
  refine ⟨Set.Subset.rfl,fun _ _ ↦ rfl,?_⟩
  intro x hx y hy ne
  exact ⟨x,y,0,0,{x},{y},hx,hy,Path.nil _,Path.nil _,Set.singleton_subset_iff.mpr hx,
    Set.singleton_subset_iff.mpr hy,Set.disjoint_singleton.mpr ne⟩

end GroupOptimization.GeneralDeltaIP.Signed
