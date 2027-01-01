import GeneralDeltaIP.AstraDisk.CrownDrawing

/-! # Face names on the two halves of every edge and cyclically on each cap -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

namespace Rings

variable {E V B : Type} {n : B → ℕ} {a b : E → V}
    {v : V → Plane} {p : Gleams n → V} {c : B → Plane}
    {u : E → Plane} {J : E × Bool → Set Plane} {U : B → Set Sphere}
    {Y : Gleams n → Set Plane} {L R : Extended E n → Set Plane} {z : Plane}

lemma Picture.priv (g : Picture a b v u J) : PrivateEnds (v ∘ a) (v ∘ b) u :=
  ⟨g.point,fun _ ↦ ⟨fun m ↦ disjoint_left.mp g.fresh (mem_range_self _) m,
    fun m ↦ disjoint_left.mp g.fresh (mem_range_self _) m⟩⟩

lemma Crown.spoke (h : Crown a b v u J U p c Y) {i : Gleams n} {e}
    (m : u e ∈ Y i) : False :=
  disjoint_left.mp h.fresh ⟨p i,(h.hit i m (.inl (.inr (mem_range_self _)))).symm⟩
    (mem_range_self _)

variable [Finite E] [Finite B]

lemma Crown.mid (h : Crown a b v u J U p c Y) (e : E) :
    twoDirections (full v u c J Y) (u e) := by
  obtain ⟨φ,_⟩ := h.draw.rotation (x := u e) (.inl (.inr (mem_range_self _)))
  let i : Bool → AtVertex (arcs J Y) (u e) :=
    fun b ↦ ⟨.inl (e,b),Arm.right (h.sketch.edge (e,b)).2⟩
  have ne : i false ≠ i true := by
    intro k
    have r : Sum.inl (e,false) = (Sum.inl (e,true) : Extended E n) := congrArg Subtype.val k
    simp at r
  refine ⟨(φ (i false)).val,(φ (i true)).val,
    fun k ↦ ne (φ.injective (Subtype.ext k)),Subset.antisymm ?_
      (insert_subset (φ _).property (singleton_subset_iff.mpr (φ _).property))⟩
  intro d hd
  obtain ⟨⟨⟨f,b⟩|j,hf⟩,eq⟩ := φ.surjective ⟨d,hd⟩
  · have fe : f = e := Bisected.only h.sketch h.priv (i := (f,b)) hf
    subst f
    cases b
    · exact .inl (congrArg Subtype.val eq.symm)
    exact .inr (congrArg Subtype.val eq.symm)
  exact (h.spoke (i := j) hf).elim

lemma Crown.half (h : Crown a b v u J U p c Y)
    (s : TwoFaces (arcs J Y) (nodes v u c) L R) (e) (i : Bool) :
    sides (full v u c J Y) (u e) = {L (.inl (e,i)),R (.inl (e,i))} := by
  have g := h.draw
  have m : u e ∈ nodes v u c := .inl (.inr (mem_range_self _))
  obtain ⟨r,hr⟩ := g.poly.localRadius (u e)
  obtain ⟨d,eq⟩ := g.one m (e := .inl (e,i)) (Arm.right (h.sketch.edge (e,i)).2)
  have l : d ∈ directions (arcs J Y (.inl (e,i))) (u e) := eq.ge rfl
  obtain ⟨t,ht,lt,hp⟩ := g.short m l hr.1
  have mem : u e + t • d ∈ Metric.ball (u e) r :=
    Metric.mem_ball.mpr (by rw [radialPoint l.1 ht]; exact lt)
  exact ((h.mid e).near (g.poly.dirs _) hr mem (g.sub _ hp.1)).trans (s _ _ hp)

omit [Finite E] [Finite B] in
lemma Crown.poles (h : Crown a b v u J U p c Y) (s : B) :
    ∃ e : Fin (n s + 1) ≃ AtVertex (arcs J Y) (c s), ∀ i, (e i).val = .inr ⟨s,i⟩ := by
  let f : Fin (n s + 1) → AtVertex (arcs J Y) (c s) :=
    fun i ↦ ⟨.inr ⟨s,i⟩,(h.pointOn ⟨s,i⟩).1⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,fun i ↦ rfl⟩
  · intro i j eq
    have d : (⟨s,i⟩ : Gleams n) = ⟨s,j⟩ := Sum.inr.inj (congrArg Subtype.val eq)
    exact eq_of_heq (Sigma.mk.inj d).2
  rintro ⟨e|⟨t,j⟩,l⟩
  · exact (h.off s (h.sketch.sub e l)).elim
  have eq : s = t := h.same (subset_closure (h.wheel s).pole) (h.sub ⟨t,j⟩ l)
  subst t
  exact ⟨j,rfl⟩

omit [Finite E] [Finite B] in
lemma Crown.read [Fintype B] [Fintype E] (h : Crown a b v u J U p c Y)
    (s : TwoFaces (arcs J Y) (nodes v u c) L R) :
    ∃ q : Gleams n → Set Plane, ∀ t, CycleSides (U t)
      (fun i ↦ L (.inr ⟨t,i⟩)) (fun i ↦ R (.inr ⟨t,i⟩)) (fun i ↦ q ⟨t,i⟩) := by
  have ex (t) : ∃ q, CycleSides (U t)
      (fun i ↦ L (.inr ⟨t,i⟩)) (fun i ↦ R (.inr ⟨t,i⟩)) q := by
    apply (h.wheel t).read (h.meet t)
    · intro i z m
      apply s
      rw [h.draw.trace]
      exact m
    intro f
    obtain ⟨e,eq⟩ := h.poles t
    refine Eq.trans ?_ (h.draw.sectorsEven (x := c t) (.inr (mem_range_self _)) s f)
    exact Fintype.sum_equiv e _ _ (fun i ↦ by rw [eq])
  choose q k using ex
  exact ⟨fun i ↦ q i.1 i.2,k⟩

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
