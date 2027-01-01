import GeneralDeltaIP.AstraDisk.PlaneDuality

/-! # The two half-edges determine the same faces at the subdivision point -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric Function
open scoped Classical

variable {E : Type} {a b : E → Plane} {m : E → Plane} {J : E × Bool → Set Plane} {W : Set Plane}
    {x y z d w : Plane} {A B C D : Set Plane} {r t : ℝ} {U V : Set Sphere}
    {L R : E × Bool → Set Plane}

abbrev Bisected (a b m : E → Plane) (J : E × Bool → Set Plane) (W : Set Plane) :=
  Drawing (firstEnd a b) (m ∘ Prod.fst) J W

structure PrivateEnds (a b m : E → Plane) : Prop where
  inj : Injective m
  fresh : ∀ e, a e ∉ range m ∧ b e ∉ range m

lemma PrivateEnds.off (p : PrivateEnds a b m) (i : E × Bool) : firstEnd a b i ∉ range m := by
  unfold firstEnd
  split
  · exact (p.fresh i.1).2
  exact (p.fresh i.1).1

lemma Bisected.middle (g : Bisected a b m J W) (e : E) : m e ∈ W :=
  ((g.vertices (e,false)).ge (.inr rfl)).1

lemma Bisected.only (g : Bisected a b m J W) (p : PrivateEnds a b m)
    {e : E} {i : E × Bool} (hit : m e ∈ J i) : i.1 = e := by
  rcases (g.vertices i).le ⟨g.middle e,hit⟩ with eq|eq
  · exact (p.off i ⟨e,eq⟩).elim
  exact p.inj (mem_singleton_iff.mp eq).symm

lemma Bisected.two [Finite E] (g : Bisected a b m J W) (p : PrivateEnds a b m)
    (e : E) : twoDirections (drawn J W) (m e) := by
  obtain ⟨φ,_⟩ := g.rotation (g.middle e)
  let i : Bool → AtVertex J (m e) := fun b ↦ ⟨(e,b),Arm.right (g.edge (e,b)).2⟩
  have ne : i false ≠ i true := fun h ↦ by
    have := congrArg (fun j : AtVertex J (m e) ↦ j.val.2) h
    contradiction
  refine ⟨(φ (i false)).val,(φ (i true)).val,
    fun h ↦ ne (φ.injective (Subtype.ext h)),Subset.antisymm ?_
      (insert_subset (φ _).property (singleton_subset_iff.mpr (φ _).property))⟩
  intro d hd
  obtain ⟨⟨⟨f,b⟩,hf⟩,eq⟩ := φ.surjective ⟨d,hd⟩
  have fe : f = e := g.only p hf
  subst f
  cases b
  · exact .inl (congrArg Subtype.val eq.symm)
  exact .inr (congrArg Subtype.val eq.symm)

lemma Bisected.half [Finite E] (g : Bisected a b m J W) (p : PrivateEnds a b m)
    (s : TwoFaces J W L R) (e : E) (i : Bool) :
    sides (drawn J W) (m e) = {L (e,i),R (e,i)} := by
  obtain ⟨r,hr⟩ := g.poly.localRadius (m e)
  obtain ⟨d,eq⟩ := g.one (g.middle e) (Arm.right (g.edge (e,i)).2)
  have h : d ∈ directions (J (e,i)) (m e) := eq.ge rfl
  obtain ⟨t,ht,lt,hp⟩ := g.short (g.middle e) h hr.1
  have mem : m e + t • d ∈ ball (m e) r := mem_ball.mpr (by rw [radialPoint h.1 ht]; exact lt)
  exact ((Bisected.two g p e).near (g.poly.dirs _) hr mem (g.sub _ hp.1)).trans (s _ _ hp)

lemma Bisected.full [Finite E] (g : Bisected a b m J W) (p : PrivateEnds a b m)
    (s : TwoFaces J W L R) {e : E} (hx : x ∈ (J (e,false) ∪ J (e,true)) \ {a e,b e}) :
    sides (drawn J W) x = {L (e,false),R (e,false)} := by
  obtain ⟨mem,no⟩ := hx
  obtain ⟨i,hi⟩ : ∃ i, x ∈ J (e,i) := mem.elim (fun h ↦ ⟨false,h⟩) (fun h ↦ ⟨true,h⟩)
  by_cases hw : x ∈ W
  · rcases (g.vertices _).le ⟨hw,hi⟩ with eq|eq
    · apply (no _).elim
      rw [eq]
      cases i <;> simp [firstEnd]
    have eq' : x = m e := eq
    rw [eq']
    exact g.half p s _ _
  rw [s _ _ ⟨hi,hw⟩,← g.half p s e i]
  exact g.half p s _ _

end GroupOptimization.GeneralDeltaIP.Astra.Disk
