import GeneralDeltaIP.Paper3.WallDiskFace
import GeneralDeltaChallenges.Paper3WallRural

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Flap

open Binary Relations WallGraph Torso Function
open scoped Classical

/-! ## The four-neighbor condition forces vacant triangle faces -/

variable {V : Type} [LinearOrder V] {R : Set (V × V)} {Z S : Set V} {B : Set (Set V)}
    {p : Fin 4 → V} {x y z : V} {i j k : Link V}

structure Suitable (R : Set (V × V)) (Z S : Set V) : Prop where
  retained : S ⊆ Z
  size : S.ncard ≤ 3
  clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Adj Prod.fst Prod.snd R x y

theorem Suitable.link (h : Suitable R Z S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    ∃ e, Edge src dst (base R) (pt x) (pt y) e := by
  obtain ⟨e,he,ends⟩ := coreEdge (h.clique x hx y hy ne) ne
  exact ⟨e,he,ends,Sum.inl_injective.ne ne⟩

theorem extendEdge (l : Edge src dst (base R) (pt x) (pt y) j) (B : Set (Set V)) :
    Edge src dst (drawn R B) (pt x) (pt y) j := ⟨.inl l.mem,l.ends,l.diff⟩

theorem absent (R : Set (V × V)) (p : Fin 4 → V) (miss : S ∉ B) :
    Fresh src dst (drawn R B) (pt ∘ p) (hub S) := by
  constructor
  · rintro _ (⟨⟨x,y⟩,_,rfl⟩|⟨T,hT,v,_,rfl⟩)
    · simp [Angular.incident,src,dst,hub]
    simp [Angular.incident,src,dst,hub,arm,show T ≠ S from fun h ↦ miss (h ▸ hT)]
  intro i
  simp [pt,hub]

omit [LinearOrder V] in
theorem ray (S : Set V) (x : V) : Arm src dst (hub S) (pt x) (arm S x) :=
  ⟨rfl,rfl,by simp [pt,hub]⟩

theorem noPocket [Fintype V] (fit : Rural.Fit Prod.fst Prod.snd R Z p)
    (valid : ∀ T ∈ B, Suitable R Z T) (h : Suitable R Z S)
    (outside : ∀ T ∈ B, ¬ T ⊆ S) :
    Drains src dst (drawn R B) (pt ∘ p) (pt '' S) := by
  intro U rim step
  have out (x) (hx : x ∉ S) : pt x ∉ pt '' S := by
    rintro ⟨y,hy,eq⟩
    exact hx (Sum.inl.inj eq ▸ hy)
  have covered (x) (hx : x ∈ Z) (miss : pt x ∉ pt '' S) : pt x ∈ U := by
    let D := {v ∈ Z | v ∉ S ∧ pt v ∉ U}
    have off : D ⊆ Z \ Set.range p := by
      rintro v ⟨vz,vs,vu⟩
      refine ⟨vz,?_⟩
      rintro ⟨n,rfl⟩
      exact vu (rim n (out _ vs))
    have surround : fringe Prod.fst Prod.snd R (Z \ D) D ⊆ S := by
      rintro y ⟨⟨yz,yd⟩,v,hv,edge⟩
      by_contra ys
      have yu : pt y ∈ U := by_contra fun h ↦ yd ⟨yz,ys,h⟩
      have ne : y ≠ v := fun eq ↦ yd (eq.symm ▸ hv)
      obtain ⟨e,he,sides⟩ := coreEdge edge.flip ne
      exact hv.2.2 (step _ (out _ ys) yu _ (out _ hv.2.1) ⟨e,.inl he,sides⟩)
    by_contra bad
    have big := fit.four D off ⟨x,hx,fun xs ↦ miss ⟨_,xs,rfl⟩,bad⟩
    exact (by decide : ¬ 4 ≤ 3) (big.trans ((Set.ncard_le_ncard surround).trans h.size))
  rintro e (he | ⟨T,hT,v,hv,rfl⟩)
  · obtain ⟨⟨x,hx,l⟩,y,hy,r⟩ := coreEnds fit he
    rw [← l,← r]
    exact ⟨covered _ hx,covered _ hy⟩
  refine ⟨?_,covered _ ((valid T hT).retained hv)⟩
  intro miss
  obtain ⟨y,hy,ys⟩ := Set.not_subset.mp (outside T hT)
  exact step _ (out _ ys) (covered _ ((valid T hT).retained hy) (out _ ys)) _ miss
    ⟨arm T y,.inr ⟨T,hT,y,hy,rfl⟩,.inr ⟨rfl,rfl⟩⟩

theorem triangleOnly (xy : Edge src dst (base R) (pt x) (pt y) j)
    (xz : Edge src dst (base R) (pt x) (pt z) k)
    (yz : Edge src dst (base R) (pt y) (pt z) i) (B : Set (Set V)) :
    ∀ t ∈ drawn R B, src t ∈ ({pt x,pt y,pt z} : Set (Node V)) →
      dst t ∈ ({pt x,pt y,pt z} : Set (Node V)) → t = j ∨ t = k ∨ t = i := by
  rintro t (ht|⟨T,_,v,_,rfl⟩) l r
  · have simple := coreSimple R
    have id (e) (he : e ∈ base R) {a b : Node V} (edge : Edge src dst (base R) a b e)
        (a' : src t = a) (b' : dst t = b) : t = e := by
      apply simple.2 t ht e he
      rw [a',b']
      exact edge.ends
    have rev (e) (he : e ∈ base R) {a b : Node V} (edge : Edge src dst (base R) a b e)
        (b' : src t = b) (a' : dst t = a) : t = e := by
      apply simple.2 t ht e he
      rw [a',b']
      exact edge.ends.symm
    rcases l with l|l|l <;> rcases r with r|r|r
    · exact (simple.1 t ht (l.trans r.symm)).elim
    · exact .inl (id j xy.mem xy l r)
    · exact .inr (.inl (id k xz.mem xz l r))
    · exact .inl (rev j xy.mem xy l r)
    · exact (simple.1 t ht (l.trans r.symm)).elim
    · exact .inr (.inr (id i yz.mem yz l r))
    · exact .inr (.inl (rev k xz.mem xz l r))
    · exact .inr (.inr (rev i yz.mem yz l r))
    exact (simple.1 t ht (l.trans r.symm)).elim
  simp [src,arm,pt] at l

end GroupOptimization.GeneralDeltaIP.Paper.S3.Flap
