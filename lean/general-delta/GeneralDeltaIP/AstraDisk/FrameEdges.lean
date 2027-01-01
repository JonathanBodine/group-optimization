import GeneralDeltaIP.AstraDisk.FrameSquare

/-! # Matching the four sides of a reference square to the four arcs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Metric Topology Filter EuclideanGeometry Schoenflies.Plane
open scoped OnePoint

variable {U V C D A B E F S T K L : Set Sphere} {p q : Bridge C D U V}
    {x y : Sphere}

namespace Frame

abbrev vert (t s : unitInterval) := grid (t,s)
abbrev horiz (t s : unitInterval) := grid (s,t)
abbrev sides := range (vert 0) ∪ range (vert 1)
abbrev rim := sides ∪ range (horiz 1) ∪ range (horiz 0)

lemma rim_eq : rim = OnePoint.some '' frontier (closedSquare 0 1) := by
  ext z
  constructor
  · rintro (((⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)
    · exact (grid_border _).mpr (.inl (.inl rfl))
    · exact (grid_border _).mpr (.inl (.inr rfl))
    · exact (grid_border _).mpr (.inr (.inl rfl))
    · exact (grid_border _).mpr (.inr (.inr rfl))
  intro m
  have sub : frontier (closedSquare (0 : Plane) 1) ⊆ closedSquare 0 1 :=
    fun _ h ↦ (mem_frontier_closedSquare.mp h).le
  obtain ⟨⟨i,j⟩,rfl⟩ := grid_range.ge (image_mono sub m)
  rcases (grid_border _).mp m with (h|h)|h|h <;> dsimp at h <;> subst_vars
  · exact .inl (.inl (.inl (mem_range_self j)))
  · exact .inl (.inl (.inr (mem_range_self j)))
  · exact .inl (.inr (mem_range_self i))
  · exact .inr (mem_range_self i)

lemma align_v (t : unitInterval) (k : Trace K x y) : Align (vert t) k.f (range (vert t)) K := by
  refine ⟨grid_cont.comp (continuous_const.prodMk continuous_id),k.cont,rfl,k.cover,?_⟩
  intro i j
  rw [k.inj.eq_iff]
  exact ⟨fun e ↦ congrArg Prod.snd (grid_inj e),congrArg _⟩

lemma align_h (t : unitInterval) (k : Trace K x y) : Align (horiz t) k.f (range (horiz t)) K := by
  refine ⟨grid_cont.comp (continuous_id.prodMk continuous_const),k.cont,rfl,k.cover,?_⟩
  intro i j
  rw [k.inj.eq_iff]
  exact ⟨fun e ↦ congrArg Prod.fst (grid_inj e),congrArg _⟩

lemma cross {u v : Sphere} (k : Trace K x y) (l : Trace L u v)
    (a b i j : unitInterval) (hit : k.f b = l.f a)
    (meet : ∀ z ∈ K, z ∈ L → z = k.f b) :
    vert a i = horiz b j ↔ k.f i = l.f j := by
  constructor
  · intro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (grid_inj e)
    exact hit
  intro e
  have h := meet _ (k.mem i) (e.symm ▸ l.mem j)
  rw [k.inj h,l.inj (e.symm.trans (h.trans hit))]

variable (a : Bar p) (b : Bar q) (c : Trace E p.b q.b) (d : Trace A p.a q.a)

abbrev param := ((↥unitInterval ⊕ ↥unitInterval) ⊕ ↥unitInterval) ⊕ ↥unitInterval
def source : param → Sphere :=
  Sum.elim (Sum.elim (Sum.elim (vert 0) (vert 1)) (horiz 1)) (horiz 0)
def target : param → Sphere := Sum.elim (Sum.elim (Sum.elim a.f b.f) c.f) d.f

lemma align (h : Gates p q) (k : AnnularHalf p q A E S) :
    Align source (target a b c d) rim (frame p q A E) := by
  have ca := k.onLower.trans (h.curve₁.rim h.side₁)
  have ce := k.onUpper.trans (h.curve₂.rim h.side₂)
  have first := (align_v 0 a).merge (align_v 1 b) (by
    intro i j
    exact iff_of_false (fun e ↦ zero_ne_one (congrArg Prod.fst (grid_inj e)))
      (disjoint_iff_forall_ne.mp h.paths (a.mem i) (b.mem j)))
  have second := first.merge (align_h 1 c) (by
    rintro (i|i) j
    · exact cross a c _ _ i j (a.target.trans c.source.symm)
        (fun z u v ↦ (p.hitRight z u (ce v)).trans a.target.symm)
    exact cross b c _ _ i j (b.target.trans c.target.symm)
      (fun z u v ↦ (q.hitRight z u (ce v)).trans b.target.symm))
  refine second.merge (align_h 0 d) ?_
  rintro ((i|i)|i) j
  · exact cross a d _ _ i j (a.source.trans d.source.symm)
      (fun z u v ↦ (p.hitLeft z u (ca v)).trans a.source.symm)
  · exact cross b d _ _ i j (b.source.trans d.target.symm)
      (fun z u v ↦ (q.hitLeft z u (ca v)).trans b.source.symm)
  exact iff_of_false (fun e ↦ one_ne_zero (congrArg Prod.snd (grid_inj e)))
    (disjoint_iff_forall_ne.mp h.disks.symm (ce (c.mem i)) (ca (d.mem j)))

end Frame

end GroupOptimization.GeneralDeltaIP.Astra.Disk
