import GeneralDeltaIP.AstraDisk.FaceSums

/-! # The face test supported on one side of a drawn Jordan curve -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {J : E → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E → Set Plane}

def inside (U : Set Sphere) (A : Set Plane) : ZMod 2 :=
  if OnePoint.some '' A ⊆ U then 1 else 0

lemma inside.yes (reg : Region (OnePoint.some '' C)ᶜ U) (sub : C ⊆ A)
    (f : B ∈ sides A x) (m : y ∈ B) (hu : (y : Sphere) ∈ U) : inside U B = 1 := by
  obtain ⟨⟨p,hp,rfl⟩,_⟩ := f
  have con : IsConnected (faceAt A p) := ⟨⟨p,mem_connectedComponentIn hp⟩,
    isPreconnected_connectedComponentIn⟩
  have out : OnePoint.some '' faceAt A p ⊆ (OnePoint.some '' C)ᶜ := by
    rintro _ ⟨v,hv,rfl⟩ h
    exact connectedComponentIn_subset _ _ hv (sub (OnePoint.coe_injective.mem_set_image.mp h))
  exact ite_eq_left (reg.include (con.image _ OnePoint.continuous_coe.continuousOn)
    out ⟨_,hu,_,m,rfl⟩)

lemma inside.no (apart : Disjoint U V) (m : y ∈ B) (hv : (y : Sphere) ∈ V) :
    inside U B = 0 :=
  ite_eq_right (fun sub ↦ Set.disjoint_left.mp apart (sub ⟨_,m,rfl⟩) hv)

lemma near_side (f : B ∈ sides A x) (ho : IsOpen U) (m : (x : Sphere) ∈ U) :
    ∃ y ∈ B, (y : Sphere) ∈ U := by
  obtain ⟨y,hy,mem⟩ := _root_.mem_closure_iff.mp f.2 (finitePart U) (finitePart_open ho) m
  exact ⟨y,mem,hy⟩

lemma inside.off (s : Splits (OnePoint.some '' C)ᶜ U V) (sub : C ⊆ A) (no : x ∉ C)
    (eq : sides A x = {B,D}) : inside U B + inside U D = 0 := by
  have m : (x : Sphere) ∈ U ∪ V :=
    s.cover.ge (fun mem ↦ no (OnePoint.coe_injective.mem_set_image.mp mem))
  have b : B ∈ sides A x := eq.ge (.inl rfl)
  have d : D ∈ sides A x := eq.ge (.inr rfl)
  rcases m with m|m
  · obtain ⟨p,hp,pu⟩ := near_side b s.1 m
    obtain ⟨q,hq,qu⟩ := near_side d s.1 m
    rw [yes s.region sub b hp pu,yes s.region sub d hq qu,doubleZero]
  obtain ⟨p,hp,pu⟩ := near_side b s.2.1 m
  obtain ⟨q,hq,qu⟩ := near_side d s.2.1 m
  rw [inside.no s.apart hp pu,inside.no s.apart hq qu,doubleZero]

lemma twoDirections.equal (two : twoDirections A x) (sub : C ⊆ A)
    (ne : d ≠ w) (eq : directions C x = {d,w}) : directions A x = {d,w} := by
  obtain ⟨p,q,_,e⟩ := two
  have cover : directions C x ⊆ directions A x := Schoenflies.localDirs_mono sub
  rw [eq,e] at cover
  have a := cover (show d ∈ ({d,w} : Set Plane) from by simp)
  have b := cover (show w ∈ ({d,w} : Set Plane) from by simp)
  simp only [mem_insert_iff,mem_singleton_iff] at a b
  rw [e]
  grind [pair_comm]

lemma inside.on (pa : PolySet A) (pc : PolySet C) (j : Jordan (OnePoint.some '' C))
    (s : Splits (OnePoint.some '' C)ᶜ U V) (sub : C ⊆ A) (m : x ∈ C)
    (two : twoDirections A x) (eq : sides A x = {B,D}) :
    inside U B + inside U D = 1 := by
  obtain ⟨r,hr⟩ := pa.localRadius x
  obtain ⟨t,ht⟩ := pc.localRadius x
  obtain ⟨S,hs,rfl⟩ := pa.pieces
  obtain ⟨T,hT,rfl⟩ := pc.pieces
  let u := min r t
  have abs : radial (carrier S) x u := ⟨lt_min hr.1 ht.1,fun y h ↦ hr.2 y (h.trans (min_le_left ..))⟩
  have small : radial (carrier T) x u := ⟨abs.1,fun y h ↦ ht.2 y (h.trans (min_le_right ..))⟩
  obtain ⟨d,w,ne,pair,hU,hV⟩ := (jordanSectors T hT j x m).2 _ small U V s
  have all := two.equal sub ne pair
  obtain ⟨F,G,fg,hF,hG⟩ := (edgeSides S hs).1 _ _ d w abs ne all
  rw [pairAdd (inside U) (eq.symm.trans fg)]
  have b : F ∈ sides (carrier S) x := fg.ge (.inl rfl)
  have fin := directions_finite hs x
  obtain ⟨p,hp⟩ := ((pairSector ne all).properties fin abs).2.1.1
  obtain ⟨q,hq⟩ := ((pairSector ne.symm (all.trans (pair_comm ..))).properties fin abs).2.1.1
  rw [yes s.region sub b (hF hp) (hU ⟨_,hp,rfl⟩),no s.apart (hG hq) (hV ⟨_,hq,rfl⟩),add_zero]

end GroupOptimization.GeneralDeltaIP.Astra.Disk
