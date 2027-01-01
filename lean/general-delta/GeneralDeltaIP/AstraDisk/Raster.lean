import GeneralDeltaIP.AstraDisk.Frame

/-! # Converting a fine enough frame into disjoint tied sets with the right contacts -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Filter Topology Metric Grid
open scoped Classical

namespace Clusters

variable {n c v e : ℕ} {M : Marking c v e} {a b : Fin e → Fin v}
    {S : Fin v → Set XY} {o : Directions e} {r h : ℝ} {x y z : XY}
    {p q : Vertex n} {A B : Set XY} {i : Bool × Bool}
    {s : Fin c → Fin (n+1)} {P : Fin v → Vertex n} {w : Fin e → Vertex n}

def paint (S : Fin v → Set XY) (r h : ℝ) (w : Fin e → Vertex n) (u : Fin v) :=
  pixels n r h (S u) \ range w

lemma Scene.raster (t : Scene a b M o S) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n r (s : Fin c → Fin (n+1)) (P : Fin v → Vertex n) (w : Fin e → Vertex n),
      Frame M S r h s P w → Scaled a b M o s (paint S r h w) w := by
  filter_upwards [self_mem_nhdsWithin,avoidsNeighbors t.unique,
    eventually_all.mpr (fun u ↦ eventually_all.mpr (fun v ↦ t.pair u v)),
    eventually_all.mpr (fun j ↦ (t.left j).contact),
    eventually_all.mpr (fun j ↦ (t.right j).contact),
    eventually_all.mpr (fun u ↦ eventually_all.mpr (fun j ↦ closedTest (t.compact u).isClosed (mark M j))),
    eventually_all.mpr (fun u ↦ eventually_all.mpr (fun i : GroupPair c ↦
      closedTest (t.compact u).isClosed (corner i)))]
    with h hh off dis first last edge group n r s P w f
  change 0 < h at hh
  have l (j) := first j n r (w j) (range w) (f.edge j) (f.inside j) (off n r w f.edge j)
  have k (j) := last j n r (w j) (range w) (f.edge j) (f.inside j) (off n r w f.edge j)
  refine ⟨f.strict,fun u v p m y ↦ dis u v n r w f.edge p m.1 y.1 m.2,?_,?_,
    fun j _ e ↦ e.2 (mem_range_self j),fun j ↦ ⟨(l j).faces,(k j).faces⟩,?_,f.assign hh⟩
  · intro u
    refine ⟨⟨P u,⟨_,t.hit u,by rw [f.node]; exact mem_closedBall_self (half_pos hh).le⟩,?_⟩,
      trim (pixels.tied hh.le (t.con u).2 (f.cover u)) ?_⟩
    · rw [f.range_iff hh,f.node]
      exact node.off t.unique u
    rintro _ ⟨m,j,rfl⟩
    rcases t.inc j u ((edge u j n r _ (f.edge j)).mp m) with rfl|rfl
    · exact ⟨_,l j⟩
    exact ⟨_,k j⟩
  · intro j i e
    exact mark.inj t.unique ((f.edge j).symm.trans ((congrArg _ e).trans (f.edge i)))
  intro i u
  rw [paint,Set.mem_sdiff,group u i n r _ (f.corner i),f.range_iff hh,f.corner]
  exact t.marked i u

end Clusters

end GroupOptimization.GeneralDeltaIP.Astra.Disk
