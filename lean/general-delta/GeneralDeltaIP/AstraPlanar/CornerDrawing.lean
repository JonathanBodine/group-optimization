import GeneralDeltaIP.AstraPlanar.Rails

/-! # Putting the three corner terminals on the outer face -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}
variable (D : Data)

def projection : Vertex D → Point :=
  Sum.elim (spot D) (fun i ↦ (stair 1 i,0))

def ray (i) := fan (stair 1 i) (spot D (anchor D i)).1

def curve : Link D → Set Point
  | .inl (.inl j) => path D (.inl (D.index.symm j))
  | .inl (.inr i) => ray D i
  | .inr j => path D (.inr j)

theorem injective_projection : Function.Injective (projection D) := by
  rintro (v|i) (w|j) h
  · have eq : basepoint D v = basepoint D w := pt_inj (plane_chart.inj h)
    exact congrArg Sum.inl (Prod.ext (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.snd eq)))
      (Fin.ext (Int.ofNat_inj.mp (congrArg Prod.fst eq))))
  · have he : (spot D v).2 = 0 := congrArg Prod.snd h
    linarith [spot_ge D v]
  · have he : 0 = (spot D w).2 := congrArg Prod.snd h
    linarith [spot_ge D w]
  · exact congrArg Sum.inr ((stair_mono zero_lt_one).injective (congrArg Prod.fst h))

theorem tile_off (e : Tiles D) (v : Vertex D) : projection D v ∉ path D e := by
  rcases v with u|i
  · exact plane_chart.avoids (tile_step D e) (basepoint D u)
  · intro h
    exact (not_le.mpr zero_lt_one) (show (1:ℝ) ≤ 0 from tile_ge D h)

theorem ray_off (i) (v : Vertex D) : projection D v ∉ ray D i := by
  intro h
  obtain ⟨a,b,_⟩ := fan_iff.mp h
  rcases v with u|i
  · exact not_lt.mpr (spot_ge D u) b
  · exact lt_irrefl _ a

theorem separate_ray {e i z} (h : z ∈ path D e) (g : z ∈ ray D i) : False :=
  not_lt.mpr (tile_ge D h) (fan_iff.mp g).2.1

theorem separate_tile {e e' z} (h : z ∈ path D e) (g : z ∈ path D e') : e = e' :=
  (plane_chart.cross (tile_step D e) (tile_step D e') h g).elim (tile_unique D)

theorem curve_unique {e f z} (h : z ∈ curve D e) (g : z ∈ curve D f) : e = f := by
  rcases e with (j|i)|a <;> rcases f with (k|l)|b <;> simp only [curve] at h g
  · have eq := Sum.inl.inj (separate_tile D h g)
    rw [D.index.symm.injective eq]
  · exact (separate_ray D h g).elim
  · cases separate_tile D h g
  · exact (separate_ray D g h).elim
  · have eq := fan_unique (stair_mono zero_lt_one).monotone (anchor_mono D)
      (fun _ _ e _ ↦ (stair_mono zero_lt_one).injective e) h g
    rw [eq]
  · exact (separate_ray D g h).elim
  · cases separate_tile D h g
  · exact (separate_ray D h g).elim
  · rw [Sum.inr.inj (separate_tile D h g)]

theorem corners_outside : Outside (corners D) (leaf D) := by
  refine ⟨projection D,curve D,⟨injective_projection D,?_,?_,?_⟩,?_,?_,fun _ ↦ rfl,stair_mono zero_lt_one⟩
  · rintro ((j|i)|a)
    · exact (plane_chart.track (tile_step D (.inl (D.index.symm j)))).symm
    · have eq : spot D (anchor D i) = ((spot D (anchor D i)).1,1) :=
        Prod.ext rfl (anchor_y D i)
      change Track (stair 1 i,0) (spot D (anchor D i)) (ray D i)
      rw [eq]
      exact fan_track _ _
    · exact plane_chart.track (tile_step D (.inr a))
  · rintro ((j|i)|a) v
    · exact tile_off D _ v
    · exact ray_off D _ v
    · exact tile_off D _ v
  · exact fun _ _ ne ↦ Set.disjoint_left.mpr fun _ a b ↦ ne (curve_unique D a b)
  · rintro (v|i)
    · exact zero_le_one.trans (spot_ge D v)
    · exact le_rfl
  · rintro ((j|i)|a) z h <;> simp only [curve] at h
    · exact zero_le_one.trans (tile_ge D h)
    · exact (fan_iff.mp h).1.le
    · exact zero_le_one.trans (tile_ge D h)

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
