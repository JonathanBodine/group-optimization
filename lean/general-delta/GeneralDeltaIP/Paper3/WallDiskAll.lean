import GeneralDeltaIP.Paper3.WallDiskPair
import GeneralDeltaIP.Paper3.WallDiskEmpty
import GeneralDeltaChallenges.Paper3WallRural

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Flap

open Binary Relations WallGraph Torso Function
open scoped Classical

/-!
## The incidence disk

Delete a smallest flap label before recursion. On the way back all
other centers have a ray outside that label, so no earlier star
occupies a needed triangular face.
-/

variable {V : Type} [LinearOrder V] [Fintype V]
    {R : Set (V × V)} {Z S : Set V} {B : Set (Set V)} {p : Fin 4 → V}

omit [Fintype V] in
theorem drawnInsert (R : Set (V × V)) (S : Set V) (B : Set (Set V)) :
    drawn R (insert S B) = (arm S '' S) ∪ drawn R B := by
  ext e
  simp only [drawn,Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_image]
  constructor
  · rintro (h | ⟨T,rfl|h,z⟩)
    · exact .inr (.inl h)
    · exact .inl z
    exact .inr (.inr ⟨T,h,z⟩)
  rintro (h|h|⟨T,h,z⟩)
  · exact .inr ⟨S,.inl rfl,h⟩
  · exact .inl h
  exact .inr ⟨T,.inr h,z⟩

theorem addFlap (fit : Rural.Fit Prod.fst Prod.snd R Z p)
    (valid : ∀ T ∈ B, Suitable R Z T) (h : Suitable R Z S)
    (outside : ∀ T ∈ B, ¬ T ⊆ S) (old : Faces.Disk src dst (drawn R B) (pt ∘ p)) :
    Faces.Disk src dst (drawn R (insert S B)) (pt ∘ p) := by
  have fresh := absent R p (show S ∉ B from fun hs ↦ outside S hs Set.Subset.rfl)
  rw [drawnInsert]
  have size := h.size
  interval_cases n : S.ncard
  · have eq : S = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun live ↦
      (Nat.ne_of_gt ((Set.ncard_pos (Set.toFinite _)).mpr live)) n)
    subst S
    simpa using old
  · obtain ⟨x,rfl⟩ := Set.ncard_eq_one.mp n
    simpa only [Set.image_singleton,Set.singleton_union] using
      oneDisk fresh (ray _ x) old
  · obtain ⟨x,y,ne,rfl⟩ := Set.ncard_eq_two.mp n
    obtain ⟨j,xy⟩ := h.link (x := x) (y := y) (by simp) (by simp) ne
    simpa only [Set.image_insert_eq,Set.image_singleton,Set.insert_union,Set.singleton_union] using
      twoDisk fresh (ray _ x) (ray _ y) (extendEdge xy B) old
  obtain ⟨x,y,z,dxy,dxz,dyz,rfl⟩ := Set.ncard_eq_three.mp n
  obtain ⟨j,xy⟩ := h.link (x := x) (y := y) (by simp) (by simp) dxy
  obtain ⟨k,xz⟩ := h.link (x := x) (y := z) (by simp) (by simp) dxz
  obtain ⟨i,yz⟩ := h.link (x := y) (y := z) (by simp) (by simp) dyz
  obtain ⟨F,_,_,c,d,q,witness⟩ := old
  have empty := noPocket fit valid h outside
  simp only [Set.image_insert_eq,Set.image_singleton] at empty
  obtain ⟨l,r,u,wit,corner⟩ := triangleCorner witness (extendEdge xy B)
    (extendEdge xz B) (extendEdge yz B) (triangleOnly xy xz yz B) empty
  simpa only [Set.image_insert_eq,Set.image_singleton,Set.insert_union,Set.singleton_union] using
    threeDisk fresh (ray _ x) (ray _ y) (ray _ z) (extendEdge xy B) (extendEdge xz B)
      (Sum.inl_injective.ne dyz) wit corner

theorem allFlaps (fit : Rural.Fit Prod.fst Prod.snd R Z p)
    (valid : ∀ T ∈ B, Suitable R Z T) : Faces.Disk src dst (drawn R B) (pt ∘ p) := by
  induction eqn : B.ncard using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    rcases Set.eq_empty_or_nonempty B with rfl | live
    · exact drawnEmpty fit
    obtain ⟨S,hs,minimum⟩ := Set.exists_min_image B Set.ncard B.toFinite live
    let A := B \ {S}
    have good : ∀ T ∈ A, Suitable R Z T := fun T ht ↦ valid T ht.1
    have less : A.ncard < n := by
      have pos := (Set.ncard_pos (Set.toFinite _)).mpr live
      rw [show A = B \ {S} from rfl,Set.ncard_sdiff_singleton_of_mem hs]
      omega
    have off (T) (ht : T ∈ A) (sub : T ⊆ S) : False :=
      ht.2 (Set.eq_of_subset_of_ncard_le sub (minimum T ht.1))
    have back : insert S A = B := by
      ext x
      simp only [A,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
      by_cases eq : x = S <;> simp [eq,hs]
    exact back ▸ addFlap fit good (valid S hs) off (ih _ less good rfl)

omit [LinearOrder V] in
theorem incidence (fit : Rural.Fit Prod.fst Prod.snd R Z p)
    (valid : ∀ T ∈ B, Suitable R Z T) : Flap.Disk p B := by
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact ⟨drawn R B,fun T ht v hv ↦ .inr ⟨T,ht,v,hv,rfl⟩,allFlaps fit valid⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap
