import GeneralDeltaIP.AstraDisk.GeneralArcs
import GeneralDeltaIP.AstraDisk.Side
import Schoenflies.SkeletonAccess

/-! # Straight access to a polygonal Jordan disk -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z w : Plane} {A B C D : Set Plane} {S : Set (Plane × Plane)} {O : Set Sphere}

lemma carrier_cover (hs : S.Finite) : carrier S = ∅ ∪ Schoenflies.cover hs.toFinset.toList := by
  simp only [carrier,Schoenflies.cover,Schoenflies.Piece.seg,seg,Finset.mem_toList,
    Set.Finite.mem_toFinset,empty_union]

lemma local_radius (hs : S.Finite) (hx : x ∈ carrier S) :
    ∃ r, Schoenflies.IsLocalRadius (carrier S) x r :=
  Schoenflies.exists_isLocalRadius finite_empty (carrier_cover hs) hx

lemma access_segment (hs : S.Finite) (hj : Jordan (OnePoint.some '' carrier S))
    (ho : Region (OnePoint.some '' carrier S)ᶜ O) (hx : x ∈ carrier S) :
    ∃ y ∈ finitePart O, seg x y ⊆ insert x (finitePart O) := by
  obtain ⟨r,hr⟩ := local_radius hs hx
  have fr : (x : Sphere) ∈ closure O := by
    rw [hj.closure ho]
    exact Or.inr ⟨x,hx,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,yo⟩ := mem_closure_iff.mp fr (OnePoint.some '' ball x r)
    (OnePoint.isOpen_image_coe.mpr isOpen_ball) ⟨x,mem_ball_self hr.pos,rfl⟩
  refine ⟨y,yo,?_⟩
  have out : y ∉ carrier S := fun h ↦ ho.2.1 yo ⟨_,h,rfl⟩
  let U := connectedComponentIn (ball x r \ carrier S) y
  have mem : y ∈ U := mem_connectedComponentIn ⟨hy,out⟩
  have con : IsConnected U := ⟨⟨y,mem⟩,isPreconnected_connectedComponentIn⟩
  have sub : OnePoint.some '' U ⊆ O := by
    apply ho.include (con.image _ OnePoint.continuous_coe.continuousOn) _ ⟨_,yo,_,mem,rfl⟩
    rintro _ ⟨z,hz,rfl⟩ h
    exact (connectedComponentIn_subset _ _ hz).2 (OnePoint.coe_injective.mem_set_image.mp h)
  rw [seg,segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with e|lt
  · rw [← e,AffineMap.lineMap_apply_zero]
    exact Or.inl rfl
  right
  rcases ht.2.eq_or_lt with e|le
  · rw [e,AffineMap.lineMap_apply_one]
    exact yo
  have hm : AffineMap.lineMap x y t ∈ openSegment ℝ x y := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨t,⟨lt,le⟩,rfl⟩
  exact sub ⟨_,hr.openSegment_subset_connectedComponentIn hy out hm,rfl⟩

def Into (D : Set Plane) (x y : Plane) := ∃ A ⊆ D, ∃ B, Chain false x y A B

lemma Into.along {s : Bool} (h : Into D x y) (p : Chain s y z A B) (sub : A ⊆ D) :
    Into D x z := by
  induction p with
  | start => exact h
  | step _ _ ih =>
    obtain ⟨C,hc,F,path⟩ := ih (subset_union_left.trans sub)
    exact ⟨_,union_subset hc (subset_union_right.trans sub),_,path.step (by simp)⟩

lemma Into.single (h : seg x y ⊆ D) : Into D x y :=
  ⟨_,union_subset (singleton_subset_iff.mpr (h (left_mem_segment ..))) h,_,
    Chain.start.step (by simp)⟩

theorem polygonAccess : PolygonAccess := by
  intro S hs hj O ho x y hx hy ne
  obtain ⟨u,hu,hxu⟩ := access_segment hs hj ho hx
  obtain ⟨v,hv,hyv⟩ : ∃ v ∈ finitePart O, seg y v ⊆ insert y (finitePart O) := by
    rcases hy with hy|hy
    · exact access_segment hs hj ho hy
    exact ⟨y,hy,by simp [seg]⟩
  let D := insert x (insert y (finitePart O))
  have first : Into D x u := Into.single (hxu.trans (insert_subset_insert (subset_insert _ _)))
  have middle : Into D x v := by
    by_cases eq : u = v
    · exact eq ▸ first
    obtain ⟨A,B,path,sub,_⟩ := generalArcs O (hj.isOpen ho) ho.1 ∅ finite_empty u v eq hu hv
      (by simp [carrier]) (by simp [carrier])
    exact first.along path.1 ((show A ⊆ finitePart O from image_subset_iff.mp sub).trans
      ((subset_insert _ _).trans (subset_insert _ _)))
  obtain ⟨A,hA,B,h⟩ := middle
  have last : seg v y ⊆ D := by rw [seg,segment_symm]; exact hyv.trans (subset_insert _ _)
  obtain ⟨F,hF,G,_,simple⟩ := simplifyPaths _ _ _ _ (h.step (z := y) (by simp)) ne
  refine ⟨F,G,simple,?_⟩
  rintro _ ⟨p,⟨hp,no⟩,rfl⟩
  have hd : p ∈ D := union_subset hA last (hF hp)
  exact (hd.resolve_left fun e ↦ no (.inl e)).resolve_left fun e ↦ no (.inr e)

theorem polygonalPaths : PolygonalPaths := ⟨simplifyPaths,generalArcs,polygonAccess⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
