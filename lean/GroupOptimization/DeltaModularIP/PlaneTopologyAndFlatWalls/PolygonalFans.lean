import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.JordanCurvesAndCrosscutsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {C : PolygonalPath} {x y z : ℂ} {A B T : Set ℂ} {D : Set Sphere}

private theorem polygonalFans_aux_join (a : polygonalFans_aux_arc A x y)
    (b : polygonalFans_aux_arc B y z) (meet : A ∩ B ⊆ {y}) :
    polygonalFans_aux_arc (A ∪ B) x z := by
  have ne : x ≠ z := by
    rintro rfl
    exact (polygonalFans_aux_points a).2.2 (meet ⟨(polygonalFans_aux_points a).1,
      (polygonalFans_aux_points b).2.1⟩)
  obtain ⟨P,ha,rfl⟩ := a
  obtain ⟨Q,hb,rfl⟩ := b
  obtain ⟨U,len,l,r,sl,sr,sub⟩ := Disk.DrawingFacts.append P Q (ha.2.2.1.trans hb.2.1.symm)
  have na := ha.1
  refine ⟨U,⟨by omega,(l _ (Nat.zero_le _)).trans ha.2.1,by rw [len,r,hb.2.2.1],ne,?_,?_⟩,sub⟩
  · intro i hi
    by_cases lt : i < P.n
    · rw [l _ lt.le,l _ lt]
      exact ha.2.2.2.2.1 i lt
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
    rw [r,add_assoc,r]
    exact hb.2.2.2.2.1 k (by omega)
  intro i j lt hj w hw
  by_cases lj : j < P.n
  · rw [sl j lj,sl i (lt.trans lj)] at hw
    rw [l j lj.le]
    exact ha.2.2.2.2.2 i j lt lj hw |>.imp_right fun h ↦ h.1.elim
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lj)
  have hk : k < Q.n := by omega
  rw [sr] at hw
  by_cases li : i < P.n
  · rw [sl _ li] at hw
    obtain rfl : w = y := meet ⟨Disk.DrawingFacts.piece li hw.1,Disk.DrawingFacts.piece hk hw.2⟩
    have k0 := (Disk.DrawingFacts.ends hb hk).1 hw.2
    have last := (Disk.DrawingFacts.ends ha li).2 hw.1
    exact .inl ⟨by omega,by rw [r,k0,hb.2.1]⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt li)
  rw [sr] at hw
  rcases hb.2.2.2.2.2 m k (by omega) hk hw with ⟨ek,ez⟩|⟨hc,_⟩
  · exact .inl ⟨by omega,by rw [r,ez]⟩
  exact hc.elim

private theorem polygonalFans_aux_top (a : polygonalFans_aux_arc A x y) :
    Disk.Arc (liftPlane A) x y ∧ Disk.Polygonal (liftPlane A) := by
  obtain ⟨P,⟨hn,rfl,rfl,_,simple⟩,rfl⟩ := a
  obtain ⟨f,hc,eq,first,last,_,hi⟩ := planeLocalStructure_aux_chain simple hn False.elim
  have pos : 0 < (P.n : ℝ) := by exact_mod_cast hn
  let e := Equiv.Set.imageOfInjOn f (Set.Icc 0 P.n) (hi id)
  have ce : Continuous e := (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  refine ⟨?_,P.parts,by simp only [liftPlane,locus,Set.image_iUnion,linePart]⟩
  rw [← eq,← first,← last]
  refine ⟨(iccHomeoI (0:ℝ) P.n pos).symm.trans ce.homeoOfEquivCompactToT2,?_,?_⟩
  · change f ((iccHomeoI (0:ℝ) P.n pos).symm 0).val = _
    simp
  change f ((iccHomeoI (0:ℝ) P.n pos).symm 1).val = _
  simp

private theorem polygonalFans_aux_closed (hd : PolygonalDisk D) : Disk.ClosedDisk D := by
  obtain ⟨P,O,hp,ho,rfl⟩ := hd
  exact ⟨_,O,planeLocalStructure_aux_curve hp,⟨P.parts,by
    simp only [liftPlane,locus,Set.image_iUnion,linePart]⟩,ho,rfl⟩

private theorem polygonalFans_aux_cutDisk (a : polygonalFans_aux_arc A x y)
    (b : polygonalFans_aux_arc B x y) (meet : A ∩ B ⊆ {x,y})
    (h : D ∈ Disk.components (liftPlane A ∪ liftPlane B)ᶜ) : PolygonalDisk (closure D) := by
  obtain ⟨P,hp,rfl⟩ := a
  obtain ⟨Q,hq,rfl⟩ := polygonalFans_aux_reverse b
  obtain ⟨C,hc,_,eq⟩ := Disk.DrawingFacts.close hp hq meet
  refine ⟨C,D,hc,?_,rfl⟩
  simpa only [Side,Disk.components,Set.mem_ofPred_eq,eq,liftPlane,Set.image_union] using h

private theorem polygonalFans_aux_cut (hd : PolygonalDisk D)
    (a : polygonalFans_aux_arc A x y) (b : polygonalFans_aux_arc B x y)
    (front : frontier D = liftPlane (A ∪ B)) (meet : A ∩ B ⊆ {x,y}) :
    ∃ (T : Set ℂ) (F H : Set Sphere),
      polygonalFans_aux_arc T x y ∧ liftPlane (T \ {x,y}) ⊆ interior D ∧
      D = F ∪ H ∧ PolygonalDisk F ∧ PolygonalDisk H ∧
      frontier F = liftPlane (T ∪ A) ∧ frontier H = liftPlane (T ∪ B) ∧
      Disjoint (interior F) H ∧ Disjoint (interior H) F := by
  obtain ⟨hx,hy,ne⟩ := polygonalFans_aux_points a
  obtain ⟨hx',hy',_⟩ := polygonalFans_aux_points b
  have fx : (x : Sphere) ∈ frontier D := front.symm.subset ⟨x,.inl hx,rfl⟩
  have fy : (y : Sphere) ∈ frontier D := front.symm.subset ⟨y,.inl hy,rfl⟩
  obtain ⟨P,hp,inside⟩ := polygonalPaths.2.2 D x y hd fx (.inl fy) ne
  let T := locus P.parts
  have t : polygonalFans_aux_arc T x y := ⟨P,hp,rfl⟩
  obtain ⟨ht,poly⟩ := polygonalFans_aux_top t
  have sub : liftPlane T \ {↑x,↑y} ⊆ interior D := by
    rintro _ ⟨⟨w,hw,rfl⟩,off⟩
    refine inside ⟨w,⟨hw,?_⟩,rfl⟩
    rintro (rfl|e)
    · exact off (.inl rfl)
    exact off (.inr (congrArg (fun z : ℂ ↦ (z : Sphere)) e))
  have inter : liftPlane A ∩ liftPlane B = {↑x,↑y} := by
    rw [liftPlane,liftPlane,← Set.image_inter OnePoint.coe_injective]
    have both := Set.Subset.antisymm meet (Set.pair_subset_iff.mpr ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩)
    rw [both,Set.image_pair]
  obtain ⟨S,U,_,_,hs,hu,_,_,f,g,cover,seam⟩ := Disk.crosscuts _ _ _ _ _ _
    (polygonalFans_aux_closed hd) (OnePoint.coe_injective.ne ne) fx fy ht poly sub
    (polygonalFans_aux_top a).1 (polygonalFans_aux_top b).1
    (by simp only [front,liftPlane,Set.image_union]) inter
  have apart (X) (hx : X ⊆ A ∪ B) : T ∩ X ⊆ {x,y} := by
    rintro z ⟨hz,hz'⟩
    by_contra he
    have hi := inside ⟨z,⟨hz,he⟩,rfl⟩
    exact (show (z : Sphere) ∈ frontier D from front.symm.subset ⟨z,hx hz',rfl⟩).2 hi
  refine ⟨T,closure S,closure U,t,inside,cover.symm,
    polygonalFans_aux_cutDisk t a (apart A Set.subset_union_left) hs,
    polygonalFans_aux_cutDisk t b (apart B Set.subset_union_right) hu,
    by simp only [f,liftPlane,Set.image_union],by simp only [g,liftPlane,Set.image_union],
    Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · intro z h₁ h₂
    have hit : z ∈ frontier (closure S) := f.symm.subset (.inl (seam.subset ⟨interior_subset h₁,h₂⟩))
    exact hit.2 h₁
  intro z h₁ h₂
  have hit : z ∈ frontier (closure U) := g.symm.subset (.inl (seam.subset ⟨h₂,interior_subset h₁⟩))
  exact hit.2 h₁

private theorem polygonalFans_aux_halves (ne : x ≠ y) (hz : z ∈ openSegment ℝ x y) :
    segment ℝ z x ∪ segment ℝ z y = segment ℝ x y ∧
    segment ℝ z x ∩ segment ℝ z y = {z} := by
  have hit := openSegment_subset_segment _ _ _ hz
  have left := (convex_segment x y).segment_subset hit (left_mem_segment ℝ _ _)
  have right := (convex_segment x y).segment_subset hit (right_mem_segment ℝ _ _)
  refine ⟨Set.Subset.antisymm (Set.union_subset left right) ?_,Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ⟨left_mem_segment _ _ _,left_mem_segment _ _ _⟩)⟩
  · intro w hw
    rw [← insert_endpoints_openSegment] at hw
    rcases hw with rfl|rfl|hw
    · exact .inl (right_mem_segment _ _ _)
    · exact .inr (right_mem_segment _ _ _)
    rw [segment_eq_image_lineMap] at hit
    rcases openSegment_subset_union _ _ (Set.image_subset_range _ _ hit) hw with h|h|h
    · exact .inl (h.symm ▸ left_mem_segment _ _ _)
    · exact .inl (by rw [segment_symm]; exact openSegment_subset_segment _ _ _ h)
    exact .inr (openSegment_subset_segment _ _ _ h)
  rintro w ⟨a,b⟩
  by_contra off
  change w ≠ z at off
  have along (u : ℂ) (nu : u ≠ z) (h : w ∈ segment ℝ z u) :
      direction z w = direction z u := by
    rw [segment_eq_image'] at h
    obtain ⟨t,ht,rfl⟩ := h
    exact planeLocalStructure_aux_along (ht.1.lt_of_ne (by rintro e; exact off (by simp [← e]))) nu
  obtain ⟨nx,ny,_,opp⟩ := planeLocalStructure_aux_open hz ne
  have eq := (along _ ny b).symm.trans ((along _ nx a).trans opp)
  have un := planeLocalStructure_aux_unit ny
  rw [neg_eq_self.mp eq.symm,norm_zero] at un
  exact zero_ne_one un

private theorem polygonalFans_aux_split (a : polygonalFans_aux_arc A x y) :
    ∃ c S T, polygonalFans_aux_arc S c x ∧ polygonalFans_aux_arc T c y ∧
      S ∪ T = A ∧ S ∩ T = {c} := by
  obtain ⟨P,⟨hn,rfl,rfl,ne,simpP⟩,rfl⟩ := a
  let c := midpoint ℝ (P.w 0) (P.w 1)
  have hz : c ∈ openSegment ℝ (P.w 0) (P.w 1) := midpoint_mem_openSegment _ _
  obtain ⟨nx,ny,_⟩ := planeLocalStructure_aux_open hz (simpP.1 _ hn)
  have cy : c ≠ P.w P.n := fun e ↦
    planeLocalStructure_aux_nonbend simpP False.elim (i := 0) hn hz ⟨_,Set.mem_Iic.mpr le_rfl,e.symm⟩
  let S := segment ℝ c (P.w 0)
  let Q : PolygonalPath := ⟨P.n,fun i ↦ if i = 0 then c else P.w i⟩
  have arc : polygonalFans_aux_arc S c (P.w 0) := by
    let L : PolygonalPath := ⟨1,fun i ↦ if i = 0 then c else P.w 0⟩
    refine ⟨L,⟨le_rfl,rfl,rfl,nx.symm,?_,?_⟩,?_⟩
    · intro i hi
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact nx.symm
    · intro i j lt hj
      change j < 1 at hj
      omega
    ext w
    rw [polygonalPaths_aux_locus]
    simp [L,S]
  obtain ⟨both,meet⟩ := polygonalFans_aux_halves (simpP.1 _ hn) hz
  have sub : S ⊆ linePart (P.step 0) := Set.subset_union_left.trans both.subset
  have step (i) (hi : i ≠ 0) : Q.step i = P.step i := by simp [Q,PolygonalPath.step,hi]
  have le (i) : linePart (Q.step i) ⊆ linePart (P.step i) := by
    by_cases h : i = 0
    · subst i; exact Set.subset_union_right.trans both.subset
    rw [step i h]
  have hQ : Q.Arc c (P.w P.n) := by
    refine ⟨hn,rfl,by simp [Q,show P.n ≠ 0 by omega],cy,?_,?_⟩
    · intro i hi
      by_cases h : i = 0
      · subst i; exact ny.symm
      simpa [Q,h] using simpP.1 _ hi
    intro i j lt hj w hw
    rcases simpP.2 _ _ lt hj ⟨le i hw.1,le j hw.2⟩ with ⟨adj,e⟩|⟨no,_⟩
    · exact .inl ⟨adj,by simpa [Q,show j ≠ 0 by omega] using e⟩
    exact no.elim
  refine ⟨c,S,locus Q.parts,arc,⟨Q,hQ,rfl⟩,Set.Subset.antisymm
    (Set.union_subset (sub.trans (Disk.DrawingFacts.piece hn)) ?_) ?_,
    Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
      ⟨left_mem_segment _ _ _,Disk.DrawingFacts.piece (i := 0) hQ.1 (left_mem_segment _ _ _)⟩)⟩
  · intro z hz
    obtain ⟨i,hi,h⟩ := polygonalPaths_aux_locus.mp hz
    exact Disk.DrawingFacts.piece (C := P) hi (le i h)
  · intro z hz
    obtain ⟨i,hi,h⟩ := polygonalPaths_aux_locus.mp hz
    by_cases i0 : i = 0
    · subst i
      exact (both.symm.subset h).imp_right (fun m ↦ Disk.DrawingFacts.piece (i := 0) hQ.1 m)
    exact .inr (Disk.DrawingFacts.piece (C := Q) hi (by rw [step i i0]; exact h))
  rintro w ⟨hw,hw'⟩
  obtain ⟨i,hi,h⟩ := polygonalPaths_aux_locus.mp hw'
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · exact meet.subset ⟨hw,h⟩
  rcases simpP.2 0 i pos hi ⟨sub hw,le i h⟩ with ⟨eq,e⟩|⟨no,_⟩
  · rw [eq] at e
    exact (ny (e.symm.trans (show w = c from meet.subset
      ⟨hw,e.symm ▸ right_mem_segment ℝ c (P.w 1)⟩))).elim
  exact no.elim

variable {d : ℕ} [NeZero d] {u : Fin d → ℂ} {α : Fin d → PolygonalPath}
    {i j : Fin d}

private def polygonalFans_aux_tail (α : Fin d → PolygonalPath) (i : Fin d) :=
  {w | ∃ k ≥ i, w ∈ locus (α k).parts}

private theorem polygonalFans_aux_succ (hi : i.val+1 < d) :
    (i+1).val = i.val+1 := Fin.val_add_one_of_lt' hi

private theorem polygonalFans_aux_last (hd : 2 ≤ d) (hi : i.val+1 = d) :
    i+1 = 0 ∧ polygonalFans_aux_tail α i = locus (α i).parts := by
  constructor
  · apply Fin.ext
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < d),hi,Nat.mod_self,Fin.val_zero]
  ext w
  refine ⟨?_,fun h ↦ ⟨i,le_rfl,h⟩⟩
  rintro ⟨k,le,h⟩
  obtain rfl : k = i := by omega
  exact h

private theorem polygonalFans_aux_decomp (hi : i.val+1 < d) :
    polygonalFans_aux_tail α i = locus (α i).parts ∪ polygonalFans_aux_tail α (i+1) := by
  have s := polygonalFans_aux_succ hi
  ext w
  constructor
  · rintro ⟨k,le,h⟩
    rcases le.eq_or_lt with rfl|lt
    · exact .inl h
    exact .inr ⟨k,by omega,h⟩
  rintro (h|⟨k,hk,h⟩)
  · exact ⟨i,le_rfl,h⟩
  exact ⟨k,by omega,h⟩

variable (hx : BoundaryArcs D u α (· + 1))

include hx

private theorem polygonalFans_aux_arcAt (i : Fin d) :
    polygonalFans_aux_arc (locus (α i).parts) (u i) (u (i+1)) := ⟨_,hx.2.1 i,rfl⟩

private theorem polygonalFans_aux_boundary (i : Fin d) :
    liftPlane (polygonalFans_aux_tail α i) ⊆ frontier D := by
  rw [hx.2.2.1]
  rintro _ ⟨w,⟨k,_,h⟩,rfl⟩
  exact Set.mem_iUnion.mpr ⟨_,w,h,rfl⟩

private theorem polygonalFans_aux_mark (i : Fin d) : (u i : Sphere) ∈ frontier D :=
  polygonalFans_aux_boundary hx i
    ⟨_,⟨i,le_rfl,(polygonalFans_aux_points (polygonalFans_aux_arcAt hx i)).1⟩,rfl⟩

private theorem polygonalFans_aux_tailMeet (hd : 2 ≤ d) (pos : 0 < i.val) (lt : i.val+1 < d) :
    locus (α i).parts ∩ polygonalFans_aux_tail α (i+1) ⊆ {u (i+1)} := by
  have zero : (0 : Fin d).val = 0 := rfl
  have s := polygonalFans_aux_succ lt
  rintro w ⟨hw,k,le,hw'⟩
  obtain ⟨a,b⟩ := hx.2.2.2 i k (by omega) ⟨hw,hw'⟩
  rcases a with e|e
  · rcases b with h|h
    · have := hx.1 (e.symm.trans h)
      omega
    have same : i = k+1 := hx.1 (e.symm.trans h)
    by_cases ek : k.val+1 = d
    · rw [(polygonalFans_aux_last (α := α) hd ek).1] at same
      omega
    have := polygonalFans_aux_succ (i := k) (by omega)
    omega
  exact e

private theorem polygonalFans_aux_tailArc (hd : 2 ≤ d) (i : Fin d) (pos : 0 < i.val) :
    polygonalFans_aux_arc (polygonalFans_aux_tail α i) (u i) (u 0) := by
  by_cases hi : i.val+1 = d
  · obtain ⟨last,eq⟩ := polygonalFans_aux_last (α := α) hd hi
    rw [eq,← last]
    exact polygonalFans_aux_arcAt hx i
  have lt : i.val+1 < d := by omega
  have s := polygonalFans_aux_succ lt
  rw [polygonalFans_aux_decomp lt]
  apply polygonalFans_aux_join (polygonalFans_aux_arcAt hx i)
    (polygonalFans_aux_tailArc hd (i+1) (by omega))
  exact polygonalFans_aux_tailMeet hx hd pos lt
termination_by d - i.val
decreasing_by omega

omit hx in
private theorem polygonalFans_aux_le (h : PolygonalDisk D) : frontier D ⊆ D := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact isClosed_closure.frontier_subset

private structure polygonalFans_aux_data (D : Set Sphere) (u : Fin d → ℂ)
    (α : Fin d → PolygonalPath) (j : Fin d) (c : ℂ)
    (Y : Fin d → Set ℂ) (F : Fin d → Set Sphere) : Prop where
  center : (c : Sphere) ∈ interior D
  spoke : ∀ i ≤ j, polygonalFans_aux_arc (Y i) c (u i)
  inside : ∀ i ≤ j, liftPlane (Y i \ {u i}) ⊆ interior D
  meet : ∀ i ≤ j, ∀ k ≤ j, i ≠ k → Y i ∩ Y k = {c}
  cover : ∀ z, z ∈ D ↔ ∃ i ≤ j, z ∈ F i
  disk : ∀ i ≤ j, PolygonalDisk (F i)
  apart : ∀ i ≤ j, ∀ k ≤ j, i ≠ k → Disjoint (interior (F i)) (F k)
  done : ∀ i < j, frontier (F i) = liftPlane (Y i ∪ locus (α i).parts ∪ Y (i+1))
  last : frontier (F j) = liftPlane (Y j ∪ polygonalFans_aux_tail α j ∪ Y 0)

private theorem polygonalFans_aux_base (hd : 2 ≤ d) (hD : PolygonalDisk D) :
    ∃ c Y F, polygonalFans_aux_data D u α 1 c Y F := by
  have zero : (0 : Fin d).val = 0 := rfl
  have one : (1 : Fin d).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < d)]
  have start := polygonalFans_aux_arcAt hx 0
  rw [zero_add] at start
  have tail := polygonalFans_aux_reverse (polygonalFans_aux_tailArc hx hd 1 (by omega))
  have front : frontier D = liftPlane (locus (α 0).parts ∪ polygonalFans_aux_tail α 1) := by
    have e := polygonalFans_aux_decomp (α := α) (i := 0) (by omega)
    rw [zero_add] at e
    rw [← e]
    apply Set.Subset.antisymm _ (polygonalFans_aux_boundary hx _)
    rw [hx.2.2.1]
    intro z hz
    obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨w,⟨i,by omega,hw⟩,rfl⟩
  have meet : locus (α 0).parts ∩ polygonalFans_aux_tail α 1 ⊆ {u 0,u 1} := by
    rintro w ⟨hw,k,hk,hw'⟩
    simpa only [zero_add] using (hx.2.2.2 0 k (by omega) ⟨hw,hw'⟩).1
  obtain ⟨T,L,H,arc,inside,cover,l,h,fl,fh,lh,hl⟩ :=
    polygonalFans_aux_cut hD start tail front meet
  obtain ⟨c,A,B,a,b,un,ab⟩ := polygonalFans_aux_split arc
  obtain ⟨ca,xa,na⟩ := polygonalFans_aux_points a
  obtain ⟨cb,xb,nb⟩ := polygonalFans_aux_points b
  rw [← un] at inside fl fh
  let Y := fun i : Fin d ↦ if i = 0 then A else B
  let F := fun i : Fin d ↦ if i = 0 then L else H
  have en : (1 : Fin d) ≠ 0 := by omega
  have cases' (i : Fin d) (hi : i ≤ 1) : i = 0 ∨ i = 1 := by omega
  have left : liftPlane (A \ {u 0}) ⊆ interior D := by
    rintro _ ⟨w,⟨hw,off⟩,rfl⟩
    refine inside ⟨_,⟨.inl hw,?_⟩,rfl⟩
    rintro (he|he)
    · exact off he
    have eq : w = u 1 := he
    exact nb ((show w = c from ab.subset ⟨hw,eq.symm ▸ xb⟩).symm.trans eq)
  have right : liftPlane (B \ {u 1}) ⊆ interior D := by
    rintro _ ⟨w,⟨hw,off⟩,rfl⟩
    refine inside ⟨_,⟨.inr hw,?_⟩,rfl⟩
    rintro (he|he)
    · exact na ((show w = c from ab.subset ⟨he.symm ▸ xa,hw⟩).symm.trans he)
    exact off he
  refine ⟨c,Y,F,left ⟨_,⟨ca,na⟩,rfl⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases cases' i hi with rfl|rfl <;> simp [Y,en,a,b]
  · intro i hi
    rcases cases' i hi with rfl|rfl <;> simp only [Y,ite_true,ite_eq_right en]
    · exact left
    exact right
  · intro i hi k hk ik
    rcases cases' i hi with rfl|rfl <;> rcases cases' k hk with rfl|rfl <;>
      first | exact (ik rfl).elim | simp [Y,en,ab,Set.inter_comm B A]
  · intro z
    rw [cover]
    constructor
    · rintro (hz|hz)
      · exact ⟨0,by omega,by simpa [F] using hz⟩
      exact ⟨1,le_rfl,by simpa [F,en] using hz⟩
    rintro ⟨i,hi,hz⟩
    rcases cases' i hi with rfl|rfl
    · exact .inl (by simpa [F] using hz)
    exact .inr (by simpa [F,en] using hz)
  · intro i hi
    rcases cases' i hi with rfl|rfl <;> simp [F,en,l,h]
  · intro i hi k hk ik
    rcases cases' i hi with rfl|rfl <;> rcases cases' k hk with rfl|rfl <;>
      first | exact (ik rfl).elim | simp [F,en,lh,hl]
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp only [F,Y,ite_true,zero_add,ite_eq_right en,fl]
    congr 1
    exact Set.union_right_comm _ _ _
  simp only [F,Y,ite_true,ite_eq_right en,fh]
  congr 1
  ac_rfl

variable {c : ℂ} {Y : Fin d → Set ℂ} {F : Fin d → Set Sphere}

omit hx in
private theorem polygonalFans_aux_avoid (data : polygonalFans_aux_data D u α j c Y F)
    {k : Fin d} (hi : i ≤ j) (hk : k ≤ j) :
    Disjoint (interior (F i)) (liftPlane (Y k)) := by
  have sub : liftPlane (Y k) ⊆ frontier (F k) := by
    rcases hk.eq_or_lt with rfl|lt
    · rw [data.last]
      exact Set.image_mono (Set.subset_union_left.trans Set.subset_union_left)
    rw [data.done k lt]
    exact Set.image_mono (Set.subset_union_left.trans Set.subset_union_left)
  by_cases same : i = k
  · subst i
    exact Set.disjoint_left.mpr fun _ a b ↦ (sub b).2 a
  exact (data.apart _ hi _ hk same).mono_right (sub.trans (polygonalFans_aux_le (data.disk _ hk)))

private theorem polygonalFans_aux_nextCut (hd : 2 ≤ d) (data : polygonalFans_aux_data D u α j c Y F)
    (pos : 0 < j.val) (lt : j.val+1 < d) :
    ∃ (T : Set ℂ) (L H : Set Sphere),
      polygonalFans_aux_arc T c (u (j+1)) ∧ liftPlane (T \ {c,u (j+1)}) ⊆ interior (F j) ∧
      F j = L ∪ H ∧ PolygonalDisk L ∧ PolygonalDisk H ∧
      frontier L = liftPlane (Y j ∪ locus (α j).parts ∪ T) ∧
      frontier H = liftPlane (T ∪ polygonalFans_aux_tail α (j+1) ∪ Y 0) ∧
      Disjoint (interior L) H ∧ Disjoint (interior H) L := by
  have zero : (0 : Fin d).val = 0 := rfl
  have sj := polygonalFans_aux_succ lt
  let A := locus (α j).parts
  let B := polygonalFans_aux_tail α (j+1)
  have sub : liftPlane A ⊆ frontier D := by
    rw [hx.2.2.1]; exact Set.subset_iUnion (fun k ↦ liftPlane (locus (α k).parts)) j
  have sub' : liftPlane B ⊆ frontier D := polygonalFans_aux_boundary hx _
  have meet {Z : Set ℂ} (hZ : liftPlane Z ⊆ frontier D) (k) (hk : k ≤ j) :
      Y k ∩ Z ⊆ {u k} := by
    rintro z ⟨a,b⟩
    by_contra off
    exact (hZ ⟨_,b,rfl⟩).2 (data.inside k hk ⟨_,⟨a,off⟩,rfl⟩)
  have a := polygonalFans_aux_join (data.spoke j le_rfl)
    (polygonalFans_aux_arcAt hx j) (meet sub j le_rfl)
  have b := polygonalFans_aux_join (data.spoke 0 (by omega))
    (polygonalFans_aux_reverse (polygonalFans_aux_tailArc hx hd (j+1) (by omega)))
    (meet sub' 0 (by omega))
  have tail : A ∩ B ⊆ {u (j+1)} := polygonalFans_aux_tailMeet hx hd pos lt
  have common : (Y j ∪ A) ∩ (Y 0 ∪ B) ⊆ {c,u (j+1)} := by
    rintro z ⟨a'|a',b'|b'⟩
    · exact .inl ((data.meet _ le_rfl _ (by omega : (0 : Fin d) ≤ j) (by omega)).subset ⟨a',b'⟩)
    · have ez : z = u j := meet sub' _ le_rfl ⟨a',b'⟩
      exact .inr (tail ⟨ez.symm ▸ (polygonalFans_aux_points (polygonalFans_aux_arcAt hx j)).1,b'⟩)
    · have ez : z = u 0 := meet sub _ (by omega) ⟨b',a'⟩
      exact .inr (tail ⟨a',ez.symm ▸ (polygonalFans_aux_points
        (polygonalFans_aux_tailArc hx hd (j+1) (by omega))).2.1⟩)
    exact .inr (tail ⟨a',b'⟩)
  have front : frontier (F j) = liftPlane (Y j ∪ A ∪ (Y 0 ∪ B)) := by
    rw [data.last,polygonalFans_aux_decomp lt]
    unfold A B
    congr 1
    ac_rfl
  obtain ⟨T,L,H,t,inside,cover,l,r,fl,fh,lh,hl⟩ :=
    polygonalFans_aux_cut (data.disk _ le_rfl) a b front common
  exact ⟨T,L,H,t,inside,cover,l,r,by rw [fl]; congr 1; ac_rfl,
    by rw [fh]; congr 1; ac_rfl,lh,hl⟩

private theorem polygonalFans_aux_add (hd : 2 ≤ d) (data : polygonalFans_aux_data D u α j c Y F)
    (pos : 0 < j.val) (lt : j.val+1 < d) :
    ∃ Y' F', polygonalFans_aux_data D u α (j+1) c Y' F' := by
  have s := polygonalFans_aux_succ lt
  have zero : (0 : Fin d).val = 0 := rfl
  obtain ⟨T,L,H,t,inside,cover,l,h,fl,fh,lh,hl⟩ := polygonalFans_aux_nextCut hx hd data pos lt
  have fj : F j ⊆ D := fun z hz ↦ (data.cover z).mpr ⟨j,le_rfl,hz⟩
  have hit (i) (le : i ≤ j) : Y i ∩ T = {c} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
      ⟨(polygonalFans_aux_points (data.spoke _ le)).1,(polygonalFans_aux_points t).1⟩)
    rintro z ⟨a,b⟩
    by_contra off
    have ne : z ≠ u (j+1) := by
      rintro rfl
      have no : u (j+1) ≠ u i := hx.1.ne (by omega)
      exact (polygonalFans_aux_mark hx _).2 (data.inside i le ⟨_,⟨a,no⟩,rfl⟩)
    exact Set.disjoint_left.mp (polygonalFans_aux_avoid data le_rfl le)
      (inside ⟨z,⟨b,fun e ↦ e.elim off ne⟩,rfl⟩) ⟨_,a,rfl⟩
  let Y' := fun i ↦ if i = j+1 then T else Y i
  let F' := fun i ↦ if i < j then F i else if i = j then L else H
  have old (i) (hi : i ≤ j) : Y' i = Y i := ite_eq_right (by omega : i ≠ j+1)
  have new : Y' (j+1) = T := ite_eq_left rfl
  have keep (i) (hi : i < j) : F' i = F i := ite_eq_left hi
  have left : F' j = L := by simp [F']
  have right : F' (j+1) = H := by simp [F',show ¬j+1 < j by omega,show j+1 ≠ j by omega]
  have subL : L ⊆ F j := cover.symm ▸ Set.subset_union_left
  have subH : H ⊆ F j := cover.symm ▸ Set.subset_union_right
  have cases' (i : Fin d) (hi : i ≤ j+1) : i < j ∨ i = j ∨ i = j+1 := by omega
  have casesY (i : Fin d) (hi : i ≤ j+1) : i ≤ j ∨ i = j+1 := by omega
  refine ⟨Y',F',data.center,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases casesY _ hi with le|rfl
    · rw [old _ le]; exact data.spoke _ le
    rw [new]; exact t
  · intro i hi
    rcases casesY _ hi with le|rfl
    · rw [old _ le]; exact data.inside _ le
    rw [new]
    rintro _ ⟨w,⟨hw,ne⟩,rfl⟩
    by_cases same : w = c
    · rw [same]; exact data.center
    exact interior_mono fj (inside ⟨w,⟨hw,fun e ↦ e.elim same ne⟩,rfl⟩)
  · intro i hi k hk ne
    rcases casesY _ hi with a|rfl <;> rcases casesY _ hk with b|rfl
    · rw [old _ a,old _ b]; exact data.meet _ a _ b ne
    · rw [old _ a,new]; exact hit _ a
    · rw [new,old _ b,Set.inter_comm]; exact hit _ b
    exact (ne rfl).elim
  · intro z
    rw [data.cover]
    constructor
    · rintro ⟨i,le,hz⟩
      rcases le.eq_or_lt with e|less
      · subst i
        rw [cover] at hz
        rcases hz with a|a
        · exact ⟨j,by omega,left.symm.subset a⟩
        exact ⟨j+1,le_rfl,right.symm.subset a⟩
      exact ⟨i,by omega,(keep i less).symm ▸ hz⟩
    rintro ⟨i,hi,hz⟩
    rcases cases' i hi with a|ei|ei <;> try subst i
    · exact ⟨_,a.le,(keep i a).subset hz⟩
    · exact ⟨j,le_rfl,subL (left.subset hz)⟩
    exact ⟨j,le_rfl,subH (right.subset hz)⟩
  · intro i hi
    rcases cases' i hi with a|ei|ei <;> try subst i
    · rw [keep _ a]; exact data.disk _ a.le
    · rw [left]; exact l
    rw [right]; exact h
  · intro i hi k hk ne
    rcases cases' i hi with a|ei|ei <;> rcases cases' k hk with b|ek|ek <;> (try subst i) <;> (try subst k)
    · rw [keep _ a,keep _ b]; exact data.apart _ a.le _ b.le ne
    · rw [keep _ a,left]; exact (data.apart _ a.le _ le_rfl a.ne).mono_right subL
    · rw [keep _ a,right]; exact (data.apart _ a.le _ le_rfl a.ne).mono_right subH
    · rw [left,keep _ b]; exact (data.apart _ le_rfl _ b.le b.ne').mono_left (interior_mono subL)
    · exact (ne rfl).elim
    · rw [left,right]; exact lh
    · rw [right,keep _ b]; exact (data.apart _ le_rfl _ b.le b.ne').mono_left (interior_mono subH)
    · rw [right,left]; exact hl
    exact (ne rfl).elim
  · intro i hi
    have le : i ≤ j := by omega
    rw [old _ le]
    rcases le.eq_or_lt with e|a
    · rw [e,left,new]; exact fl
    have := polygonalFans_aux_succ (i := i) (by omega)
    rw [keep _ a,old _ (by omega : i+1 ≤ j)]
    exact data.done _ a
  rw [right,new,old _ (by omega : (0 : Fin d) ≤ j)]
  exact fh

private theorem polygonalFans_aux_build (hd : 2 ≤ d) (hD : PolygonalDisk D)
    (i : Fin d) (pos : 0 < i.val) : ∃ c Y F, polygonalFans_aux_data D u α i c Y F := by
  by_cases first : i.val = 1
  · have hi : i = 1 := Fin.ext (by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < d),first])
    rw [hi]
    exact polygonalFans_aux_base hx hd hD
  let k : Fin d := ⟨i.val-1,by omega⟩
  have hk : k.val = i.val-1 := rfl
  obtain ⟨c,Y,F,data⟩ := polygonalFans_aux_build hd hD k (by omega)
  have lt : k.val+1 < d := by omega
  have eq : i = k+1 := Fin.ext (by rw [polygonalFans_aux_succ lt]; omega)
  rw [eq]
  exact ⟨c,polygonalFans_aux_add hx hd data (by omega) lt⟩
termination_by i.val
decreasing_by omega

end

/-- Lemma D.13 (Fans). Polygonal spokes from a finite interior point to the
cyclically ordered boundary points meet only at their center. They cut out
polygonal disks with disjoint interiors avoiding all spokes. -/
theorem polygonalFans (D : Set Sphere) (hD : PolygonalDisk D) (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (x : Fin d → ℂ) (α : Fin d → PolygonalPath) (hx : BoundaryArcs D x α (· + 1)) :
    ∃ (c : ℂ) (Y : Fin d → PolygonalPath) (F : Fin d → Set Sphere),
      (c : Sphere) ∈ interior D ∧
      (∀ j, (Y j).Arc c (x j) ∧ liftPlane (locus (Y j).parts \ {x j}) ⊆ interior D) ∧
      (∀ j k, j ≠ k → locus (Y j).parts ∩ locus (Y k).parts = {c}) ∧
      D = (⋃ j, F j) ∧
      (∀ j, PolygonalDisk (F j) ∧ frontier (F j) =
        liftPlane (locus (Y j).parts ∪ locus (α j).parts ∪ locus (Y (j+1)).parts)) ∧
      Pairwise (fun j k ↦ Disjoint (interior (F j)) (interior (F k))) ∧
      ∀ j k, Disjoint (interior (F j)) (liftPlane (locus (Y k).parts)) := by
  let j : Fin d := ⟨d-1,by omega⟩
  have last : j.val+1 = d := Nat.sub_add_cancel (by omega)
  have le (i : Fin d) : i ≤ j := by omega
  obtain ⟨c,Y,F,data⟩ := polygonalFans_aux_build hx hd hD j (by omega)
  have arcs (i) : ∃ P : PolygonalPath, P.Arc c (x i) ∧ locus P.parts = Y i := data.spoke i (le _)
  choose P hp eq using arcs
  refine ⟨c,P,F,data.center,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [eq]
    exact ⟨hp i,data.inside _ (le _)⟩
  · intro i k ne
    rw [eq,eq]
    exact data.meet _ (le _) _ (le _) ne
  · ext z
    rw [data.cover,Set.mem_iUnion]
    exact ⟨fun ⟨i,_,h⟩ ↦ ⟨i,h⟩,fun ⟨i,h⟩ ↦ ⟨i,le i,h⟩⟩
  · intro i
    refine ⟨data.disk i (le i),?_⟩
    rw [eq,eq]
    rcases (le i).eq_or_lt with rfl|lt
    · obtain ⟨zero,tail⟩ := polygonalFans_aux_last (α := α) hd last
      rw [data.last,tail,zero]
    exact data.done _ lt
  · exact fun i k ne ↦ (data.apart _ (le _) _ (le _) ne).mono_right interior_subset
  intro i k
  rw [eq]
  exact polygonalFans_aux_avoid data (le _) (le _)

end GroupOptimization.DeltaModularIP
end
