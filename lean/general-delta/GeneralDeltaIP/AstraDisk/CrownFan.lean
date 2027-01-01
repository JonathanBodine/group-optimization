import GeneralDeltaIP.AstraDisk.SpokeLaw

/-! # Label propagation around every original vertex, including rim incidences -/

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
    {F : Type} {l r : E → F} {q : Gleams n → F}
open Relations Matrix

def FanRule (a b : E → V) (p : Gleams n → V) (l r : E → F) (q : Gleams n → F) :=
  ∀ x (f : Bits F), (∀ e, Angular.incident a b x e → f (l e) = f (r e)) →
    ∃ z, Angular.uniform a b l r x f z ∧
      ∀ s i, p ⟨s,i⟩ = x → f (q ⟨s,i⟩) = z ∧ f (q ⟨s,(finRotate _).symm i⟩) = z

variable [Fintype E] [Fintype B]

lemma Crown.fan (h : Crown a b v u J U p c Y)
    (s : TwoFaces (arcs J Y) (nodes v u c) L R) {q : Gleams n → Set Plane}
    (k : ∀ t, CycleSides (U t) (fun i ↦ L (.inr ⟨t,i⟩)) (fun i ↦ R (.inr ⟨t,i⟩))
      (fun i ↦ q ⟨t,i⟩)) : FanRule a b p (front L) (front R) q := by
  intro x f same
  have vx : v x ∈ nodes v u c := .inl (.inl (mem_range_self _))
  have old (e : E × Bool) (m : v x ∈ J e) : f (L (.inl e)) = f (R (.inl e)) := by
    rcases (h.sketch.vertices e).le ⟨.inl (mem_range_self _),m⟩ with eq|eq
    · have inc : Angular.incident a b x e.1 := by
        unfold firstEnd at eq
        split at eq
        · exact .inr (h.vertex eq.symm)
        exact .inl (h.vertex eq.symm)
      have u := same _ inc
      have d := (h.half s e.1 e.2).symm.trans (h.half s e.1 false)
      rcases pairCases d with ⟨d,g⟩|⟨d,g⟩
      · rw [d,g]; exact u
      rw [d,g]; exact u.symm
    exact (disjoint_left.mp h.fresh (mem_range_self _) ⟨_,(mem_singleton_iff.mp eq).symm⟩).elim
  have next (i) (m : v x ∈ Y i) : f (L (.inr i)) = f (R (.inr i)) := by
    let d : AtVertex (arcs J Y) (v x) := ⟨.inr i,m⟩
    have sum := h.draw.sectorsEven vx s f
    rw [Finset.sum_eq_single d] at sum
    · change f (L (.inr i)) + f (R (.inr i)) = 0 at sum
      exact add_right_cancel (sum.trans (doubleZero _).symm)
    · rintro ⟨e|j,hj⟩ _ ne
      · change f (L (.inl e)) + f (R (.inl e)) = 0
        rw [old _ hj,doubleZero]
      have eq : j = i := h.toCaps.inj (h.vertex ((h.hit j hj
          (.inl (.inl (mem_range_self _)))).symm.trans (h.hit i m (.inl (.inl (mem_range_self _))))))
      exact (ne (Subtype.ext (congrArg Sum.inr eq))).elim
    simp
  obtain ⟨z,l⟩ := uniform h.draw s vx f (by rintro (e|i); exact old e; exact next i)
  refine ⟨z,?_,?_⟩
  · rintro e (rfl|rfl)
    · exact l (.inl (e,false)) (Arm.left (h.sketch.edge (e,false)).2)
    have d := (h.half s e true).symm.trans (h.half s e false)
    have t := l (.inl (e,true)) (Arm.left (h.sketch.edge (e,true)).2)
    rcases pairCases d with ⟨d,g⟩|⟨d,g⟩ <;> rw [d,g] at t
    · exact t
    exact And.symm t
  rintro s i rfl
  have t := l (.inr ⟨s,i⟩) (h.pointOn ⟨s,i⟩).2
  rcases pairCases (k s i).1 with ⟨d,g⟩|⟨d,g⟩ <;> dsimp only at d g <;> rw [d,g] at t
  · exact t
  exact And.symm t

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
