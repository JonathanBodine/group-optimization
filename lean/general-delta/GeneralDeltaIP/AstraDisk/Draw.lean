import GeneralDeltaChallenges.AstraDiskFaces
import GeneralDeltaIP.AstraDisk.Spokes
import GeneralDeltaIP.AstraDisk.LocalGeometry

/-! # The local fan of a polygonal drawing -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

abbrev PolySet (A : Set Plane) := PTrace (OnePoint.some '' A)

lemma PolySet.pieces (h : PolySet A) : ∃ S, S.Finite ∧ carrier S = A := by
  obtain ⟨S,hs,e⟩ := h
  exact ⟨S,hs,OnePoint.coe_injective.image_injective e⟩

lemma PolySet.finite (h : A.Finite) : PolySet A := by
  apply PTrace.finite (h.image _)
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,rfl⟩

lemma PolySet.union (h : PolySet A) (k : PolySet B) : PolySet (A ∪ B) := by
  rw [PolySet,image_union]
  exact PTrace.union h k

lemma PolySet.biUnion {I : Type} {S : Set I} {f : I → Set Plane} (hs : S.Finite)
    (h : ∀ i ∈ S, PolySet (f i)) : PolySet (⋃ i ∈ S, f i) := by
  simp only [PolySet,image_iUnion]
  exact PTrace.biUnion hs h

lemma PolySet.dirs (h : PolySet A) (x : Plane) : (directions A x).Finite := by
  obtain ⟨S,hs,rfl⟩ := h.pieces
  exact directions_finite hs x

lemma PolySet.localRadius (h : PolySet A) (x : Plane) : ∃ r, radial A x r := by
  obtain ⟨S,hs,rfl⟩ := h.pieces
  obtain ⟨r,hr,cond⟩ := radial.exists hs x
  exact ⟨r,cond _ hr le_rfl⟩

lemma PolySet.unionDirs (h : PolySet A) (k : PolySet B) (x : Plane) :
    directions (A ∪ B) x = directions A x ∪ directions B x := by
  obtain ⟨S,hs,rfl⟩ := h.pieces
  obtain ⟨T,ht,rfl⟩ := k.pieces
  have eq : carrier S ∪ carrier T = carrier (S ∪ T) := by simp only [carrier,biUnion_union]
  rw [directions_eq hs,directions_eq ht,eq,directions_eq (hs.union ht)]
  ext d
  simp only [pieceDirections,mem_ofPred_eq,mem_union]
  grind

lemma PolySet.biUnionDirs {I : Type} {S : Set I} {f : I → Set Plane} (hs : S.Finite)
    (h : ∀ i ∈ S, PolySet (f i)) (x : Plane) :
    directions (⋃ i ∈ S, f i) x = ⋃ i ∈ S, directions (f i) x := by
  induction S,hs using Set.Finite.induction_on with
  | empty => simp [radial.none (notMem_empty x)]
  | @insert i S _ fin ih =>
    have rest : ∀ j ∈ S, PolySet (f j) := fun j hj ↦ h _ (mem_insert_of_mem _ hj)
    rw [biUnion_insert,biUnion_insert,PolySet.unionDirs (h i (mem_insert _ _))
      (PolySet.biUnion fin rest),ih rest]

lemma PolySet.pointDirs (W : Set Plane) (h : W.Finite) (x : Plane) : directions W x = ∅ := by
  let S : Set (Plane × Plane) := (fun w ↦ (w,w)) '' W
  have eq : W = carrier S := by simp [carrier,S,seg]
  rw [eq,directions_eq (h.image _)]
  simp [pieceDirections,seg]

lemma Drawing.sub (_g : Drawing a b J W) (e : E) : J e ⊆ drawn J W :=
  (subset_iUnion J e).trans subset_union_right

lemma Drawing.poly [Finite E] (g : Drawing a b J W) : PolySet (drawn J W) := by
  apply PolySet.union (PolySet.finite g.finite)
  simpa using PolySet.biUnion (f := J) (finite_univ (α := E)) (fun e _ ↦ (g.edge e).1)

lemma Drawing.dirs [Finite E] (g : Drawing a b J W) (x : Plane) :
    directions (drawn J W) x = ⋃ e, directions (J e) x := by
  have p : PolySet (⋃ e ∈ (univ : Set E), J e) :=
    PolySet.biUnion finite_univ fun e _ ↦ (g.edge e).1
  have eq := PolySet.unionDirs (PolySet.finite g.finite) p x
  rw [PolySet.pointDirs W g.finite, empty_union, PolySet.biUnionDirs finite_univ
    (fun e _ ↦ (g.edge e).1)] at eq
  simpa [drawn] using eq

end GroupOptimization.GeneralDeltaIP.Astra.Disk
