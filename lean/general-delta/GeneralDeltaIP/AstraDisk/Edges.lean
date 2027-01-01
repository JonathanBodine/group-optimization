import GeneralDeltaIP.AstraDisk.Germ

/-! # The two side faces are constant along a nonbranching edge -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}

lemma twoDirections.mem (h : twoDirections A x) : x ∈ A := by
  obtain ⟨d,w,_,e⟩ := h
  apply Schoenflies.mem_of_mem_localDirs (d := d)
  change d ∈ directions A x
  simp [e]

lemma pairSector (ne : d ≠ w) (eq : directions A x = {d,w}) :
    sector A x r (wedge x d w r) := by
  right
  refine ⟨d,w,?_,rfl⟩
  rw [eq]
  refine ⟨by simp,by simp,ne,?_⟩
  rintro _ (rfl|h)
  · exact Schoenflies.Plane.left_notMem_arcCCW _ _
  rw [mem_singleton_iff.mp h]
  exact Schoenflies.Plane.right_notMem_arcCCW _ _

lemma sector.pair (ne : d ≠ w) (eq : directions A x = {d,w}) (h : sector A x r B) :
    B = wedge x d w r ∨ B = wedge x w d r := by
  rcases h with ⟨sub,_⟩|⟨u,v,⟨hu,hv,h,_⟩,rfl⟩
  · exact (ne (sub (by simp [eq]) (by simp [eq]))).elim
  simp only [eq,mem_insert_iff,mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all

lemma twoDirections.touches (hf : (directions A x).Finite) (hr : radial A x r)
    (h : twoDirections A x) (hb : sector A x r B) (hy : y ∈ ball x r) (ha : y ∈ A) :
    y ∈ closure B := by
  obtain ⟨d,w,ne,eq⟩ := h
  rcases (hr.2 _ (mem_ball.mp hy).le).mp ha with ⟨rfl,_⟩|hd
  · exact hb.touches hf hr
  have hn : y - x ≠ 0 := by
    intro e
    have h0 : ‖unitDir (y-x)‖ = 1 := hd.1
    simp [e,unitDir] at h0
  have ht := norm_pos_iff.mpr hn
  have lt : ‖y - x‖ < r := by rwa [← dist_eq_norm, ← mem_ball]
  have uu : x + ‖y - x‖ • unitDir (y - x) = y := by
    rw [show ‖y - x‖ • unitDir (y - x) = y - x from Schoenflies.smul_norm_dir hn]
    abel
  have hd1 : ‖d‖ = 1 := (show d ∈ directions A x from by simp [eq]).1
  have hw1 : ‖w‖ = 1 := (show w ∈ directions A x from by simp [eq]).1
  simp only [eq,mem_insert_iff,mem_singleton_iff] at hd
  suffices h : y ∈ closure (wedge x d w r) ∧ y ∈ closure (wedge x w d r) by
    rcases hb.pair ne eq with rfl|rfl
    · exact h.1
    exact h.2
  rw [← uu]
  rcases hd with h|h
  · rw [h]
    exact radiusTouches hd1 hw1 ne ht lt
  rw [h]
  exact (radiusTouches hw1 hd1 ne.symm ht lt).symm

lemma twoDirections.near (hf : (directions A x).Finite) (hr : radial A x r)
    (h : twoDirections A x) (hy : y ∈ ball x r) (ha : y ∈ A) : sides A x = sides A y := by
  ext F
  rw [sides_iff hf hr (mem_ball_self hr.1),sides_iff hf hr hy]
  exact ⟨fun ⟨_,hw,_,ex⟩ ↦ ⟨_,hw,h.touches hf hr hw hy ha,ex⟩,
    fun ⟨_,hw,_,ex⟩ ↦ ⟨_,hw,hw.touches hf hr,ex⟩⟩

theorem edgeSides : EdgeSides := by
  intro S hs G
  constructor
  · intro x r d w hr ne eq
    have hf := directions_finite hs x
    obtain ⟨F,hf',sf⟩ := (vertexSectors S hs x r hr).1 _ (pairSector ne eq)
    have eq' : directions G x = {w,d} := eq.trans (pair_comm ..)
    obtain ⟨H,hh',sh⟩ := (vertexSectors S hs x r hr).1 _ (pairSector ne.symm eq')
    refine ⟨F,H,Subset.antisymm ?_ (insert_subset hf' (singleton_subset_iff.mpr hh')),sf,sh⟩
    intro T ht
    obtain ⟨W,hw,_,p,hp,rfl⟩ := (sides_iff hf hr (mem_ball_self hr.1)).mp ht
    obtain ⟨⟨q,_,rfl⟩,_⟩ := hf'
    obtain ⟨⟨s,_,rfl⟩,_⟩ := hh'
    rcases hw.pair ne eq with rfl|rfl
    · exact .inl (connectedComponentIn_eq (sf hp)).symm
    exact .inr (connectedComponentIn_eq (sh hp)).symm
  intro P hP deg x hx y hy
  apply hP.induction₂ (fun x y ↦ sides G x = sides G y) _
    (fun _ _ _ _ _ _ h k ↦ h.trans k) (fun _ _ _ _ h ↦ h.symm) hx hy
  intro z hz
  obtain ⟨r,hr⟩ := local_radius hs (deg z hz).mem
  have rad := (radial.iff (deg z hz).mem).mpr hr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr.pos),self_mem_nhdsWithin] with p hp hp'
  exact (deg z hz).near (directions_finite hs z) rad hp (deg p hp').mem

end GroupOptimization.GeneralDeltaIP.Astra.Disk
