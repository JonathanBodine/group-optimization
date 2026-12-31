import GeneralDeltaIP.PortRigidity.Vary
import GeneralDeltaIP.PortRigidity.Norm
import GeneralDeltaIP.PortStable.Results

/-! # A common choice of shore at a one-dimensional cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

private theorem square {f g : Form ι} (tri : triangle K f g)
    (le : silent K f g ≤ inactive K X) {x y : ι → ℚ}
    (ax : atom K x) (ay : atom K y) (nx : x ∉ inactive K X) (mem : y - x ∈ inactive K X)
    {i} (nz : x i ≠ 0) (same : y i = x i) : sizeSq f g y = sizeSq f g x := by
  have ny : y ∉ inactive K X := by
    intro h
    exact nx (by simpa using (inactive K X).sub_mem h mem)
  rw [triangularNorm tri y ay (fun h ↦ ny (le h)) i (same ▸ nz),
    triangularNorm tri x ax (fun h ↦ nx (le h)) i nz,same]

theorem oneShore : OneShore := by
  intro ι _ K X f g lk tri le dim gap
  have sub : inactive K X < K := by
    refine lt_of_le_of_ne (fun _ hz ↦ hz.1) fun e ↦ ?_
    rw [e] at dim
    omega
  obtain ⟨x,ax,nx⟩ := detect sub
  by_contra neither
  obtain ⟨y,ay,hy,left⟩ := vary lk sub dim ax nx (not_or.mp neither).1
  obtain ⟨z,az,hz,right⟩ := vary lk sub dim ax nx (not_or.mp neither).2
  let p := X.indicator (y-x)
  let q := Xᶜ.indicator (z-x)
  have hp : p ∈ inactive K X :=
    ⟨hy.2,by simpa only [p,Set.indicator_indicator,Set.inter_self] using hy.2⟩
  have hq : q ∈ inactive K X := by
    have eq : q = (z-x) - X.indicator (z-x) := by
      ext i
      by_cases h : i ∈ X <;> simp [q,h]
    exact ⟨by rw [eq]; exact K.sub_mem hz.1 hz.2,by simp [q,Set.indicator_indicator]; exact K.zero_mem⟩
  have ny : y ∉ inactive K X := by
    intro h
    exact nx (by simpa using (inactive K X).sub_mem h hy)
  have ap : atom K (x+p) := by
    convert splice dim y x ay ax ny hy using 1
    ext i
    by_cases h : i ∈ X <;> simp [p,h]
  have aq : atom K (x+q) := by
    convert splice dim x z ax az nx (by simpa using (inactive K X).neg_mem hz) using 1
    ext i
    by_cases h : i ∈ X <;> simp [q,h]
  have apq : atom K (x+p+q) := by
    have yz : y - z ∈ inactive K X := by
      simpa using (inactive K X).sub_mem hy hz
    convert splice dim y z ay az ny yz using 1
    ext i
    by_cases h : i ∈ X <;> simp [p,q,h]
  obtain ⟨⟨i,hi,nzi⟩,⟨j,hj,nzj⟩⟩ := cross ax nx
  have ep := square tri le ax ap nx (by simpa using hp) nzj (by simp [p,hj])
  have eq := square tri le ax aq nx (by simpa using hq) nzi (by simp [q,hi])
  have np : x+p ∉ inactive K X := by
    intro h
    exact nx (by simpa using (inactive K X).sub_mem h hp)
  obtain ⟨a,ha,nza⟩ := (cross ap np).1
  have epq := square tri le ap apq np (by simpa using hq) nza (by simp [q,ha])
  exact (rigid le sub.le gap x p q hp hq ep eq (epq.trans ep)).elim left right

theorem stablePair : StablePair := stableOf oneShore

end GroupOptimization.GeneralDeltaIP.PortSign
