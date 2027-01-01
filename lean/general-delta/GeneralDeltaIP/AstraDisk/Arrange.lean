import GeneralDeltaIP.AstraDisk.LatticeTags
import GeneralDeltaIP.AstraDisk.LocalRay

/-! # Moving the drawing and avoiding all forbidden sites -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric
open scoped Classical

namespace Clusters

variable {c v e : ℕ} {M : Marking c v e}
    {a b : Fin e → Fin v} {p : Fin v → Plane} {J A B : Fin e → Set Plane}
    {m d : Fin e → Plane} {o : Directions e}

structure Arrange (M : Marking c v e) (o : Directions e) (p : Fin v → Plane)
    (a b : Fin e → Fin v) (A B : Fin e → Set Plane) (m d : Fin e → Plane)
    (H : Plane → XY) : Prop where
  continuous : Continuous H
  inject : Injective H
  vertex : ∀ u, H (p u) = lattice (loc M (.inl u))
  edge : ∀ j, H (m j) = lattice (loc M (.inr j))
  germ : ∀ j, ∀ᶠ t : ℝ in 𝓝 0, H (m j + t • d j) = H (m j) + t • delta (o j)
  avoids : ∀ i : GroupPair c, (∀ x, M x ≠ some i) →
    ∀ u, lattice (unfin i) ∉ H '' star p a b A B u

lemma Pins.arrange (g : Pins a b p J m d A B) (h : Unique M) (o : Directions e) :
    ∃ H, Arrange M o p a b A B m d H := by
  let S := ⋃ u, point '' star p a b A B u
  have k : IsCompact S := isCompact_iUnion fun u ↦ (g.poly u).compact.image point.continuous
  obtain ⟨r,bound⟩ := k.isBounded.subset_closedBall 0
  let Y := fun i : GroupPair c ↦ (r+1+(i.1.val:ℝ),(i.2.val:ℝ))
  have outside (i : GroupPair c) : Y i ∉ S := by
    intro m
    have dm := mem_closedBall.mp (bound m)
    rw [Prod.dist_eq] at dm
    have z := (le_max_left ..).trans dm
    simp only [Real.dist_eq,Y,Prod.fst_zero,sub_zero] at z
    have l := (le_abs_self _).trans z
    linarith [Nat.cast_nonneg (α := ℝ) i.1.val]
  let X := Sum.elim p m
  have inj : Injective X := by
    rintro (u|j) (w|l) eq
    · exact congrArg Sum.inl (g.inj eq)
    · exact ((g.off l).2 ⟨u,eq⟩).elim
    · exact ((g.off j).2 ⟨w,eq.symm⟩).elim
    exact congrArg Sum.inr (g.injMark eq)
  have inside (x) : point (X x) ∈ S := by
    cases x with
    | inl u => exact mem_iUnion.mpr ⟨u,_,star.vertex _,rfl⟩
    | inr j => exact mem_iUnion.mpr ⟨a j,_,g.endMark (j,false),rfl⟩
  let P : Index M → XY := Sum.elim (point ∘ X) (Y ∘ Subtype.val)
  have hp : Injective P := by
    rintro (x|i) (y|j) eq
    · exact congrArg Sum.inl (inj (point.inject eq))
    · exact (outside j.val ((show point (X x) = Y j.val from eq) ▸ inside x)).elim
    · exact (outside i.val ((show point (X y) = Y i.val from eq.symm) ▸ inside y)).elim
    change Y i.val = Y j.val at eq
    simp [Y] at eq
    exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext eq.1) (Fin.ext eq.2)))
  let dir := fun (f : Fin e → XY) ↦ (Sum.elim (Sum.elim (fun _ ↦ (1:XY)) f)
    (fun _ ↦ 1) : Index M → XY)
  have good (f) (n : ∀ j, f j ≠ (0 : XY)) (i) : dir f i ≠ 0 := by
    rcases i with (u|j)|j
    · exact one_ne_zero
    · exact n j
    exact one_ne_zero
  obtain ⟨F,t⟩ := moveSites hp (good (point ∘ d) fun j ↦ point.nz (g.split j).unit)
    (lattice_inj.comp (tag_inj h)) (good (delta ∘ o) fun _ ↦ delta_nz _)
  refine ⟨F ∘ point,t.continuous.comp point.continuous,t.inject.comp point.inject,
    fun u ↦ t.point (.inl (.inl u)),fun j ↦ t.point (.inl (.inr j)),?_,?_⟩
  · intro j
    change ∀ᶠ t : ℝ in 𝓝 0, F (point (m j + t • d j)) = F (point (m j)) + t • delta (o j)
    rw [show F (point (m j)) = lattice (loc M (.inr j)) from t.point (.inl (.inr j))]
    exact t.localLine (.inl (.inr j))
  rintro i n u ⟨z,v,l⟩
  have eq : point z = Y i := t.inject (l.trans (t.point (.inr ⟨i,n⟩)).symm)
  exact outside i (eq ▸ mem_iUnion.mpr ⟨u,_,v,rfl⟩)

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
