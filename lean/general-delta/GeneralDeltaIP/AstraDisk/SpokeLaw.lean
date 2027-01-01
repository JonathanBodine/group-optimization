import GeneralDeltaIP.AstraDisk.CrownSides

/-! # Cut and face equations after suppressing subdivision vertices -/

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

def speech (a b : E → V) (p : Gleams n → V) (z : Bits E) (t : Bits (Gleams n)) :=
  ∃ (x : Bits V) (y : Bits B), z = Clique.cuts a b x ∧ ∀ i, t i = y i.1 + x (p i)

lemma Crown.lift (h : Crown a b v u J U p c Y) (z : Bits E) (t : Bits (Gleams n)) :
    speech a b p z t ↔ Gradient (start a b v c) (finish u v p) (Sum.elim (halfWord z) t) := by
  constructor
  · rintro ⟨x,y,rfl,eq⟩
    let f := extend v x (0 : Bits Plane)
    let g := extend u (x ∘ b) f
    let k := extend c y g
    have off (z) (m : z ∈ ink v u J) : k z = g z :=
      extend_apply' _ _ _ (by rintro ⟨i,rfl⟩; exact h.off i m)
    have vert (i) : k (v i) = x i := by
      rw [off _ (.inl (.inl (mem_range_self _)))]
      have e : v i ∉ range u := fun l ↦ disjoint_left.mp h.fresh (mem_range_self _) l
      exact (extend_apply' _ _ _ e).trans (h.vertex.extend_apply x _ _)
    have mid (e) : k (u e) = x (b e) :=
      (off _ (.inl (.inr (mem_range_self _)))).trans (h.point.extend_apply _ _ _)
    refine ⟨k,?_⟩
    rintro (⟨e,(_|_)⟩|i)
    · exact congrArg₂ (· + ·) (vert (a e)).symm (mid e).symm
    · change 0 = k (v (b e)) + k (u e)
      rw [vert,mid,doubleZero]
    exact (eq i).trans (congrArg₂ (· + ·) (h.inj.extend_apply y g i.1).symm (vert (p i)).symm)
  rintro ⟨f,d⟩
  refine ⟨f ∘ v,f ∘ c,funext fun e ↦ ?_,fun i ↦ d (.inr i)⟩
  have left : z e = f (v (a e)) + f (u e) := d (.inl (e,false))
  have right : 0 = f (v (b e)) + f (u e) := d (.inl (e,true))
  change z e = f (v (a e)) + f (v (b e))
  rw [left,← add_zero (f (v (a e)) + f (u e)),right,add_add_add_comm,doubleZero,add_zero]

def speechTests [Fintype E] [Fintype B] (l r : E → F) (q : Gleams n → F)
    (z : Bits E) (t : Bits (Gleams n)) :=
  ∀ f : Bits F, z ⬝ᵥ Clique.cuts l r f +
    ∑ s, ∑ i, t ⟨s,i⟩ * (f (q ⟨s,i⟩) + f (q ⟨s,(finRotate _).symm i⟩)) = 0

def front (L : Extended E n → Set Plane) (e : E) := L (.inl (e,false))

variable [Fintype E] [Fintype B]

lemma Crown.tests (h : Crown a b v u J U p c Y)
    (s : TwoFaces (arcs J Y) (nodes v u c) L R) {q : Gleams n → Set Plane}
    (k : ∀ t, CycleSides (U t) (fun i ↦ L (.inr ⟨t,i⟩)) (fun i ↦ R (.inr ⟨t,i⟩))
      (fun i ↦ q ⟨t,i⟩)) (z : Bits E) (t : Bits (Gleams n)) :
    speech a b p z t ↔ speechTests (front L) (front R) q z t := by
  rw [h.lift,(planeDuality h.draw).2 L R s]
  suffices Tests L R (Sum.elim (halfWord z) t) ↔ speechTests (front L) (front R) q z t from
    (Iff.intro FaceEquations.tests Tests.faces).trans this
  apply forall_congr'
  intro f
  simp only [Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_prod_type,Sum.elim_inl,
    Sum.elim_inr,Fintype.sum_bool,halfWord,ite_true,Bool.false_eq_true,ite_false,zero_mul,
    zero_add]
  have eq (b) (i) := pairAdd f ((k b i).1)
  simp only [eq]
  rfl

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
