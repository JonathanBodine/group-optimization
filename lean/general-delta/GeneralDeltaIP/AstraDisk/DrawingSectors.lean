import GeneralDeltaChallenges.AstraDiskStars
import GeneralDeltaIP.AstraDisk.PlaneGradients

/-! # Reading the two faces at a vertex in an actual drawing -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

lemma PolySet.fills (p : PolySet A) (hy : y ∈ ball x r) : y ∈ closure (ball x r \ A) := by
  obtain ⟨S,hs,rfl⟩ := p.pieces
  rw [_root_.mem_closure_iff]
  intro N ho hn
  obtain ⟨z,⟨hz,hb⟩,no⟩ := avoidCarrier hs (ho.inter isOpen_ball) ⟨y,hn,hy⟩
  exact ⟨z,hz,hb,no⟩

lemma radiusSides (poly : PolySet A) (hr : radial A x r) (hd : d ∈ directions A x)
    (ht : 0 < t) (lt : t < r) {u : ℝ} (hu : 0 < u) (lu : u < r) :
    sides A (x + t • d) = sides A (x + u • d) := by
  have a : x + t • d ∈ ball x r := mem_ball.mpr (by rw [radialPoint hd.1 ht]; exact lt)
  have b : x + u • d ∈ ball x r := mem_ball.mpr (by rw [radialPoint hd.1 hu]; exact lu)
  have iff' : ∀ B, sector A x r B →
      (x + t • d ∈ closure B ↔ x + u • d ∈ closure B) := by
    rintro B (⟨_,rfl⟩|⟨z,w,p,rfl⟩)
    · exact iff_of_true (poly.fills a) (poly.fills b)
    rw [p.touch hd ht lt,p.touch hd hu lu]
  ext F
  rw [sides_iff (poly.dirs x) hr a,sides_iff (poly.dirs x) hr b]
  exact ⟨fun ⟨B,s,c,p⟩ ↦ ⟨B,s,(iff' B s).mp c,p⟩,fun ⟨B,s,c,p⟩ ↦ ⟨B,s,(iff' B s).mpr c,p⟩⟩

theorem drawingSectors : DrawingSectors := by
  intro E _ a b J W g A
  obtain ⟨L,R,s⟩ := g.faces
  refine ⟨fun _ _ m ↦ g.two m,?_,L,R,s,?_⟩
  · intro x hx
    obtain ⟨φ,eq⟩ := g.rotation hx
    refine ⟨φ,fun e ↦ ?_⟩
    obtain ⟨w,h⟩ := g.one hx e.property
    rw [h,mem_singleton_iff.mp (h.le (eq e))]
  intro x hx e d hd r hr t ht lt F
  obtain ⟨u,hu,lu,m⟩ := g.short hx hd hr.1
  have dir : d ∈ directions A x := Schoenflies.localDirs_mono (g.sub e) hd
  have b : x + t • d ∈ ball x r := mem_ball.mpr (by rw [radialPoint hd.1 ht]; exact lt)
  rw [← sides_iff (g.poly.dirs x) hr b,radiusSides g.poly hr dir ht lt hu lu,s e _ m]
  rfl

end GroupOptimization.GeneralDeltaIP.Astra.Disk
