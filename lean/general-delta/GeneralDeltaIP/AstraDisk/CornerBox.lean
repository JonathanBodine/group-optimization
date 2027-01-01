import GeneralDeltaIP.AstraDisk.Thicken

/-! # Small polygonal disks in the plane chart -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z d w : Plane} {S : Set (Plane × Plane)} {A B C D : Set Plane}
    {r t : ℝ} {U V : Set Sphere}
open Filter Topology Schoenflies.Plane

open scoped OnePoint

lemma liftJordan (j : Schoenflies.IsJordanCurve A) : Jordan (OnePoint.some '' A) := by
  obtain ⟨x,hx,y,hy,ne⟩ := j.exists_ne
  obtain ⟨B,C,b,c,un,meet⟩ := j.two_arcs hx hy ne
  rw [← un,image_union]
  exact (PlaneArc.iff.mpr b).lift.join (PlaneArc.iff.mpr c).lift
    (by rw [← image_inter OnePoint.coe_injective,meet,image_pair])
    ⟨∞,by rw [← image_union]; exact OnePoint.infty_notMem_image_coe⟩

lemma liftPolygon (p : Schoenflies.IsPolygonal A) : PolySet A := by
  obtain ⟨L,rfl⟩ := p
  exact PTrace.polygonal ⟨L,(polyline_eq L).symm⟩

lemma boxDisk (x : Plane) (hr : 0 < r) :
    ∃ U, PDomain U ∧ closure U ⊆ OnePoint.some '' closedSquare x r ∧
      shade U = closedSquare x r ∧ lip U = frontier (closedSquare x r) ∧ (x : Sphere) ∈ U := by
  have j := liftJordan (Schoenflies.isJordanCurve_frontier_closedSquare x hr)
  have p := liftPolygon (Schoenflies.isPolygonal_frontier_closedSquare x hr)
  have sub : frontier (closedSquare x r) ⊆ closedSquare x r := by
    rw [frontier_closedSquare]
    exact fun _ m ↦ le_of_eq m
  have hx : x ∈ openSquare x r := by
    change supDist x x < r
    simpa
  obtain ⟨U,u,inc⟩ := convexDisk (convex_closedSquare x r) sub x
    (show supDist x x ≤ r by simpa using hr.le) j
  have d := PDomain.make p j u
  have out : OnePoint.some '' openSquare x r ⊆ (OnePoint.some '' frontier (closedSquare x r))ᶜ := by
    rintro _ ⟨v,hv,rfl⟩ mem
    exact (show supDist v x < r from hv).ne (mem_frontier_closedSquare.mp
      (OnePoint.coe_injective.mem_set_image.mp mem))
  have inner : OnePoint.some '' openSquare x r ⊆ U := by
    obtain ⟨z,hz⟩ := u.1.1
    obtain ⟨w,hw,rfl⟩ := inc (subset_closure hz)
    have m : w ∈ openSquare x r := (show supDist w x ≤ r from hw).lt_of_ne
      (fun e ↦ u.2.1 hz ⟨w,mem_frontier_closedSquare.mpr e,rfl⟩)
    exact u.include (((convex_openSquare x r).isConnected ⟨x,hx⟩).image _
      OnePoint.continuous_coe.continuousOn) out ⟨_,hz,w,m,rfl⟩
  refine ⟨U,d,inc,Subset.antisymm (fun _ m ↦ OnePoint.coe_injective.mem_set_image.mp (inc m)) ?_,
    ?_,inner ⟨x,hx,rfl⟩⟩
  · intro v hv
    rcases (show supDist v x ≤ r from hv).eq_or_lt with e|lt
    · exact j.rim u ⟨v,mem_frontier_closedSquare.mpr e,rfl⟩
    exact subset_closure (inner ⟨v,lt,rfl⟩)
  rw [lip,j.frontier u,preimage_image_eq _ OnePoint.coe_injective]

lemma smallDisk (ho : IsOpen A) (hx : x ∈ A) :
    ∃ U, PDomain U ∧ (x : Sphere) ∈ U ∧ closure U ⊆ OnePoint.some '' A := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨U,h,inc,_,_,m⟩ := boxDisk x (half_pos hr)
  refine ⟨U,h,m,inc.trans (image_mono ?_)⟩
  intro z hz
  apply sub
  rw [mem_ball,dist_eq_norm]
  have upper : supNorm (z-x) ≤ r/2 := hz
  have le := norm_le_sqrt_two_mul_supNorm (z-x)
  have sq : Real.sqrt 2 < 2 := by norm_num
  exact le.trans_lt ((mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ Real.sqrt 2)).trans_lt
    ((mul_lt_mul_of_pos_right sq (half_pos hr)).trans_eq (by ring)))

end GroupOptimization.GeneralDeltaIP.Astra.Disk
