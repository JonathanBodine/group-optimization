import GeneralDeltaIP.TerminalCorner.Basic
import GeneralDeltaIP.TerminalStar.Results

/-! # A retained pair of spokes forces the third edge to meet the first two -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Last

open Relations Function
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M V : Type} [Fintype M] [Fintype V] {S : Set K} {Q H : Submodule (ZMod 2) K}
    {e a b c : K} {p : K →ₗ[ZMod 2] K} {t : K →ₗ[ZMod 2] Bits M}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)}

private theorem meet {W : Type} [Fintype W] {x y z : Bits W} (four : wt (x+y) = 4)
    (sx : Simple x) (sy : Simple y) (nz : z ≠ 0) (sum : Simple (x+z)) :
    ∃ i ∈ support z, i ∈ support x := by
  have nx : x ≠ 0 := by
    rintro rfl
    rw [zero_add] at four
    have low := sy.light
    omega
  obtain ⟨i,j,rfl⟩ := sx.resolve_left nx
  have ne : i ≠ j := by rintro rfl; exact nx (self_pair _)
  rw [add_comm] at sum
  rcases Star.meets ne nz sum with hi|hj
  · exact ⟨i,hi,mem_pair.mpr (.inl ⟨rfl,ne⟩)⟩
  exact ⟨j,hj,mem_pair.mpr (.inr ⟨rfl,ne⟩)⟩

theorem shared (fan : Fan S Q H e p) (d : Sketch (drop S e p) Q t h)
    (cross : Crossing S H e h a b c) (phys : TwoSum S H) (nz : h (p c) ≠ 0) :
    ∃ i ∈ support (h (p c)), i ∈ support (h (a+b)) := by
  obtain ⟨x,hx,y,hy,ne,xy⟩ := fan.keep phys
  have hit : a+b ∈ S ∨ a+c ∈ S ∨ b+c ∈ S := by
    rw [cross.triple] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | exact .inl xy | exact .inr (.inl xy) |
        exact .inr (.inr xy) | rw [add_comm] at xy; tauto
  obtain ⟨ha,hb,hc⟩ := cross.on
  have sa := d.edges _ (fan.in_drop ha)
  have sb := d.edges _ (fan.in_drop hb)
  have four := cross.four
  rw [← fan.add ha.1 hb.1,map_add] at four
  have simple {u v} (hu : u ∈ outside S H) (hv : v ∈ outside S H) (sum : u+v ∈ S) :
      Simple (h (p u) + h (p v)) := by
    rw [← map_add,fan.add hu hv]
    exact d.edges _ (fan.inside sum (fan.pivot.cross hv hu))
  rw [fan.supports cross d]
  rcases hit with ab|ac|bc
  · have low := (simple ha.1 hb.1 ab).light
    omega
  · obtain ⟨i,hi,hi'⟩ := meet four sa sb nz (simple ha.1 hc.1 ac)
    exact ⟨i,hi,.inl hi'⟩
  rw [add_comm] at four
  obtain ⟨i,hi,hi'⟩ := meet four sb sa nz (simple hb.1 hc.1 bc)
  exact ⟨i,hi,.inr hi'⟩

end GroupOptimization.GeneralDeltaIP.Terminal.Last
