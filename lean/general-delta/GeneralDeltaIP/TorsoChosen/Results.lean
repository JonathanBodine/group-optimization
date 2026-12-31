import GeneralDeltaChallenges.TorsoChosen
import GeneralDeltaIP.Torso.Results

/-! # Assigning edges to the selected components and installing their flaps -/

namespace GroupOptimization.GeneralDeltaIP.Torso

open WallGraph Scenery

variable {E V : Type} {a b : E → V} {H : Set E} {A Z U : Set V}

private theorem beside (T : Selected a b H A Z U) {x y : V} (hx : x ∈ T.val)
    (hy : y ∈ A) (edge : Adj a b H x y) : y ∈ boundary a b H A Z U T ∪ T.val := by
  by_cases hz : y ∈ Z
  · exact Or.inl ⟨hz,x,hx,edge⟩
  exact Or.inr (T.property.1.full x hx y ⟨hy,hz⟩ edge)

private theorem agree {T R : Selected a b H A Z U} {x : V}
    (hx : x ∈ boundary a b H A Z U T ∪ T.val) (hr : x ∈ R.val) : T = R := by
  rcases hx with h | h
  · exact ((R.property.1.inside hr).2 h.1).elim
  exact Subtype.ext ((maximal a b H A Z).2 _ _ T.property.1 R.property.1 ⟨x,h,hr⟩)

theorem allocate : Allocate := by
  intro E V a b H A Z U sub
  choose t ht using fun e : chosen a b H A Z U ↦ e.property.2
  have ends (e : chosen a b H A Z U) :
      a e ∈ boundary a b H A Z U (t e) ∪ (t e).val ∧
      b e ∈ boundary a b H A Z U (t e) ∪ (t e).val := by
    have edge : Adj a b H (a e) (b e) := ⟨e,e.property.1,Or.inl ⟨rfl,rfl⟩⟩
    rcases ht e with h | h
    · exact ⟨Or.inr h,beside _ h (sub (.inr ⟨e,e.property.1,rfl⟩)) edge⟩
    exact ⟨beside _ h (sub (.inl ⟨e,e.property.1,rfl⟩)) edge.flip,Or.inr h⟩
  refine ⟨t,?_,ends⟩
  intro e T
  exact ⟨by rintro rfl; exact ht e,
    fun h ↦ h.elim (agree (ends e).1) (agree (ends e).2)⟩

private theorem in_piece {t : chosen a b H A Z U → Selected a b H A Z U}
    (loc : Localized a b H A Z U t) {T : Selected a b H A Z U} {x y : V}
    (hx : x ∈ T.val) (edge : Adj a b H x y) :
    Adj (a ∘ Subtype.val) (b ∘ Subtype.val) (t ⁻¹' {T}) x y := by
  obtain ⟨e,he,ends⟩ := edge
  have hit : a e ∈ T.val ∨ b e ∈ T.val := by
    rcases ends with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact Or.inl hx
    exact Or.inr hx
  let k : chosen a b H A Z U := ⟨e,he,T,hit⟩
  exact ⟨k,(loc.exact k T).mpr hit,ends⟩

theorem join : Join := by
  rintro E V a b H A Z U t loc T x ⟨_,i,hi,ex⟩ y ⟨_,j,hj,ey⟩
  have tied : Tied (a ∘ Subtype.val) (b ∘ Subtype.val) (t ⁻¹' {T}) T.val :=
    fun w same ↦ T.property.1.tied w
      (fun u hu v hv e ↦ same u hu v hv (in_piece loc hu e))
  exact (tied.adjoin hj (in_piece loc hj ey)).adjoin
    (Set.mem_insert_of_mem y hi) (in_piece loc hi ex)

theorem install : Install := by
  intro E V G H A Z U graph sub small clean S C
  obtain ⟨t,loc⟩ := allocate G.a G.b H A Z U sub
  let D : Flaps.Pieces S C V := {
    tag := t
    a := G.a ∘ Subtype.val
    b := G.b ∘ Subtype.val
    nodes := boundary G.a G.b H A Z U
    root := fun T ↦ T.property.2.choose
    mem := fun T ↦ T.property.2.choose_spec.1
    small := fun T ↦ small T.val T.property.1.inside T.property.1.tied }
  refine ⟨D,rfl,⟨fun _ he ↦ graph he.1,rfl,rfl,loc.ends,?_,?_,?_,?_⟩,?_⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hi hj ↦ ne (agree (Or.inr hi) hj)
  · intro i j
    exact Set.disjoint_left.mpr fun _ hi hj ↦ (i.property.1.inside hi).2 hj.1
  · exact fun i ↦ (clean.2 i).mono_right Set.subset_union_left
  · intro i
    apply Set.disjoint_left.mpr
    rintro _ hi (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · have off : e ∉ H := fun hh ↦ he.2 ⟨hh,i,Or.inl hi⟩
      exact Set.disjoint_left.mp (clean.2 i) hi (.inr (.inl ⟨e,⟨he.1,off⟩,rfl⟩))
    have off : e ∉ H := fun hh ↦ he.2 ⟨hh,i,Or.inr hi⟩
    exact Set.disjoint_left.mp (clean.2 i) hi (.inr (.inr ⟨e,⟨he.1,off⟩,rfl⟩))
  intro i x hx y hy _
  refine ⟨_,join G.a G.b H A Z U t loc i x hx y hy,?_⟩
  ext z
  constructor
  · rintro ⟨(rfl | rfl | hz),mem⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    exact ((i.property.1.inside hz).2 mem.1).elim
  rintro (rfl | rfl)
  · exact ⟨Or.inl rfl,hx⟩
  exact ⟨Or.inr (Or.inl rfl),hy⟩

end GroupOptimization.GeneralDeltaIP.Torso
