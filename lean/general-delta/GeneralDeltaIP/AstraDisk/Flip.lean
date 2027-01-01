import GeneralDeltaIP.AstraDisk.Diameter

/-! # A transverse crossing changes sides -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma nearFlip (hs : S.Finite) (h : Jordan (OnePoint.some '' carrier S))
    (s : Splits (OnePoint.some '' carrier S)ᶜ U V) (hx : x ∈ carrier S) (off : x ∉ tips S) :
    ∃ r > 0, ∀ y ∈ ball x r \ carrier S, ∀ z ∈ ball x r \ carrier S, z - x = -(y - x) →
      ¬ ((y : Sphere) ∈ U ↔ (z : Sphere) ∈ U) := by
  obtain ⟨r,hr⟩ := local_radius hs hx
  have rad := (radial.iff hx).mpr hr
  obtain ⟨d,w,ne,eq,su,sv⟩ := (jordanSectors S hs h x hx).2 r rad U V s
  obtain rfl := diameter hs hx off eq
  have split : ∀ p ∈ ball x r \ carrier S,
      p ∈ wedge x d (-d) r ∨ p ∈ wedge x (-d) d r := by
    intro p hp
    obtain ⟨W,hw,m⟩ := (rad.data (directions_finite hs _)).2.2.2 p hp
    rcases hw.pair ne eq with rfl|rfl
    · exact .inl m
    exact .inr m
  refine ⟨r,hr.pos,?_⟩
  intro y hy z hz reflected iff'
  rcases split y hy with iy|iy <;> rcases split z hz with iz|iz
  · exact wedge.notBoth iy iz reflected
  · exact Set.disjoint_left.mp s.apart (iff'.mp (su ⟨_,iy,rfl⟩)) (sv ⟨_,iz,rfl⟩)
  · exact Set.disjoint_left.mp s.apart (iff'.mpr (su ⟨_,iz,rfl⟩)) (sv ⟨_,iy,rfl⟩)
  exact wedge.notBoth (d := -d) (by simpa using iy) (by simpa using iz) reflected

lemma gapSame (s : Splits (OnePoint.some '' A)ᶜ U V) (con : IsPreconnected B)
    (miss : Disjoint B A) (hx : x ∈ B) (hy : y ∈ B) :
    (x : Sphere) ∈ U ↔ (y : Sphere) ∈ U := by
  have sub : OnePoint.some '' B ⊆ (OnePoint.some '' A)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ mem
    exact Set.disjoint_left.mp miss hz (OnePoint.coe_injective.mem_set_image.mp mem)
  rcases s.determine (con.image _ OnePoint.continuous_coe.continuousOn) sub with h|h
  · exact iff_of_true (h ⟨_,hx,rfl⟩) (h ⟨_,hy,rfl⟩)
  exact iff_of_false (Set.disjoint_right.mp s.apart (h ⟨_,hx,rfl⟩))
    (Set.disjoint_right.mp s.apart (h ⟨_,hy,rfl⟩))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
