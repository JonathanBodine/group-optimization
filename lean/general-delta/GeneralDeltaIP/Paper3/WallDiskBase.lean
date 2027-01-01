import GeneralDeltaIP.Paper3.WallBoundary
import GeneralDeltaIP.FacesStitch.Results
import GeneralDeltaChallenges.Paper3WallRural

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Flap

open Binary Relations WallGraph Torso Function
open scoped Classical

/-! ## A simple torso drawn in the same vertex universe as the incidence graph -/

abbrev pt {V : Type} : V → Node V := Sum.inl
abbrev hub {V : Type} : Set V → Node V := Sum.inr
abbrev arm {V : Type} (S : Set V) (v : V) : Link V := Sum.inr (S,v)

variable {V : Type} [LinearOrder V] {R : Set (V × V)} {Z : Set V}
    {p : Fin 4 → V} {x y : V}

def base (R : Set (V × V)) : Set (Link V) :=
  Sum.inl '' {e : V × V | e.1 < e.2 ∧ Adj Prod.fst Prod.snd R e.1 e.2}

def drawn (R : Set (V × V)) (B : Set (Set V)) : Set (Link V) :=
  base R ∪ {e | ∃ S ∈ B, ∃ v ∈ S, arm S v = e}

theorem coreEdge (h : Adj Prod.fst Prod.snd R x y) (ne : x ≠ y) :
    Adj src dst (base R) (pt x) (pt y) := by
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨_,⟨(x,y),⟨l,h⟩,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,⟨(y,x),⟨l,h.flip⟩,rfl⟩,.inr ⟨rfl,rfl⟩⟩

theorem fromBase (h : Adj src dst (base R) (pt x) (pt y)) :
    Adj Prod.fst Prod.snd R x y := by
  obtain ⟨_,⟨⟨u,v⟩,⟨_,edge⟩,rfl⟩,⟨l,r⟩ | ⟨l,r⟩⟩ := h
  · rw [← (show u = x from Sum.inl.inj l),← (show v = y from Sum.inl.inj r)]
    exact edge
  rw [← (show v = x from Sum.inl.inj r),← (show u = y from Sum.inl.inj l)]
  exact edge.flip

theorem coreEnds (fit : Rural.Fit Prod.fst Prod.snd R Z p) {e : Link V} (he : e ∈ base R) :
    src e ∈ pt '' Z ∧ dst e ∈ pt '' Z := by
  obtain ⟨⟨x,y⟩,⟨_,i,hi,ends⟩,rfl⟩ := he
  exact ⟨⟨x,fit.inside (touch.mpr ⟨i,hi,ends.imp And.left And.right⟩),rfl⟩,
    ⟨y,fit.inside (touch.mpr ⟨i,hi,ends.symm.imp And.left And.right⟩),rfl⟩⟩

theorem coreSimple (R : Set (V × V)) : Rural.simple src dst (base R) := by
  constructor
  · rintro _ ⟨⟨x,y⟩,⟨lt,_⟩,rfl⟩ eq
    exact lt.ne (Sum.inl.inj eq)
  rintro _ ⟨⟨x,y⟩,⟨xy,_⟩,rfl⟩ _ ⟨⟨u,v⟩,⟨uv,_⟩,rfl⟩ (⟨l,r⟩|⟨l,r⟩)
  · exact congrArg Sum.inl (Prod.ext (Sum.inl.inj l).symm (Sum.inl.inj r).symm)
  change x < y at xy
  rw [← (show u = y from Sum.inl.inj l),← (show v = x from Sum.inl.inj r)] at xy
  exact (xy.not_gt uv).elim

theorem downTied {S : Set (Node V)} (h : Tied src dst (base R) S) (sub : S ⊆ pt '' Z) :
    Tied Prod.fst Prod.snd R (pt ⁻¹' S) := by
  intro w eq i hi j hj
  apply h (Sum.elim w 0) _ (pt i) hi (pt j) hj
  intro u hu v hv edge
  obtain ⟨x,_,rfl⟩ := sub hu
  obtain ⟨y,_,rfl⟩ := sub hv
  exact eq x hu y hv (fromBase edge)

theorem baseFit [Fintype V] (fit : Rural.Fit Prod.fst Prod.snd R Z p) :
    Rural.Fit src dst (base R) (pt '' Z) (pt ∘ p) := by
  have reverse (S : Set (Node V)) (h : S ⊆ pt '' Z) : pt ⁻¹' S ⊆ Z := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := h hx
    exact (show y = x from Sum.inl.inj eq) ▸ hy
  refine ⟨?_,Sum.inl_injective.comp fit.inj,?_,?_,?_⟩
  · rintro _ (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
    · exact (coreEnds fit he).1
    exact (coreEnds fit he).2
  · rintro _ ⟨i,rfl⟩
    exact ⟨p i,fit.rim (Set.mem_range_self _),rfl⟩
  · rintro U sub ⟨u,hu⟩
    obtain ⟨x,_,rfl⟩ := (sub hu).1
    have inc : pt ⁻¹' U ⊆ Z \ Set.range p := by
      intro y hy
      exact ⟨reverse U (sub.trans Set.sdiff_subset) hy,fun ⟨i,eq⟩ ↦
        (sub hy).2 ⟨i,congrArg pt eq⟩⟩
    apply (fit.four _ inc ⟨x,hu⟩).trans
    apply Set.ncard_le_ncard_of_injOn pt _ Sum.inl_injective.injOn
    rintro y ⟨⟨yz,off⟩,v,hv,edge⟩
    exact ⟨⟨⟨_,yz,rfl⟩,off⟩,pt v,hv,coreEdge edge (fun h ↦ off (h ▸ hv))⟩
  intro S hs T ht left right dis
  exact fit.flat _ (reverse _ hs) _ (reverse _ ht) (downTied left hs) (downTied right ht)
    (dis.preimage pt)

theorem drawnEmpty [Fintype V] (fit : Rural.Fit Prod.fst Prod.snd R Z p) :
    Faces.Disk src dst (drawn R ∅) (pt ∘ p) := by
  have eq : drawn R ∅ = base R := by simp [drawn]
  rw [eq]
  exact Faces.plane _ _ _ _ _ (baseFit fit)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap
