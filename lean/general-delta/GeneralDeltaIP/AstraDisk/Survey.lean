import GeneralDeltaIP.AstraDisk.RimLaw

/-! # Finite face indices preserving the incidence geometry of edges and gaps -/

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

variable [Fintype E] [Fintype B]

structure Survey (a b : E → V) (v : V → Plane) (u : E → Plane) (J : E × Bool → Set Plane)
    (U : B → Set Sphere) (p : Gleams n → V) (l r : E → F) (q : Gleams n → F)
    (f : F → Set Plane) (A : Set Plane) : Prop where
  caps : Caps a b v u J U p
  poly : PolySet A
  sub : ink v u J ⊆ A
  two : ∀ e, twoDirections A (u e)
  edge : ∀ e, sides A (u e) = {f (l e), f (r e)}
  gap : ∀ i, ∃ y ∈ finitePart (U i.1), y ∈ f (q i) ∧ ∃ x, f (q i) ∈ sides A x
  fan : FanRule a b p l r q
  law : ∀ z t, border a b p z t ↔ rimTests l r q z t

lemma Survey.restrict {A : Set Plane} {f : F → Set Plane}
    (h : Survey a b v u J U p l r q f A) {K : Type} {g : K → F}
    {d d' : E → K} {y : Gleams n → K} (inj : Injective g)
    (el : l = g ∘ d) (er : r = g ∘ d') (eq : q = g ∘ y) :
    Survey a b v u J U p d d' y (f ∘ g) A := by
  subst l r q
  refine ⟨h.caps,h.poly,h.sub,h.two,h.edge,h.gap,?_,?_⟩
  · intro x m same
    let w := extend g m 0
    have val (i) : w (g i) = m i := inj.extend_apply ..
    obtain ⟨z,s,k⟩ := h.fan x w (by simpa only [Function.comp_apply,val])
    exact ⟨z,by simpa only [Angular.uniform,Function.comp_apply,val] using s,by simpa only [Function.comp_apply,val] using k⟩
  intro z t
  rw [h.law]
  constructor
  · intro k w b
    have e : Clique.cuts (g ∘ d) (g ∘ d') (extend g w 0) = Clique.cuts d d' w := by
      funext i
      exact congrArg₂ (· + ·) (inj.extend_apply w 0 (d i)) (inj.extend_apply w 0 (d' i))
    simpa only [Function.comp_apply,inj.extend_apply,e] using k (extend g w 0) b
  intro k w b
  exact k (w ∘ g) b

lemma Caps.survey (h : Caps a b v u J U p) :
    ∃ (F : Type) (_ : Fintype F) (l r : E → F) (q : Gleams n → F) (f : F → Set Plane) (A : Set Plane),
      Survey a b v u J U p l r q f A := by
  obtain ⟨c,Y,d⟩ := h.build
  obtain ⟨L,R,s⟩ := (planeDuality d.draw).1
  obtain ⟨q,k⟩ := d.read s
  have H : Survey a b v u J U p (front L) (front R) q id (full v u c J Y) := by
    refine ⟨h,d.draw.poly,inkSub,d.mid,fun e ↦ d.half s e false,?_,d.fan s k,Rings.rim (d.tests s k)⟩
    rintro ⟨t,i⟩
    obtain ⟨y,m,l⟩ := (k t i).2
    obtain ⟨x,g⟩ := (d.draw.interior (.inr ⟨t,i⟩)).1
    exact ⟨y,m,l,x,(s _ _ g).ge (((k t i).1).ge (.inl rfl))⟩
  let T := range (front L) ∪ range (front R) ∪ range q
  have fin : T.Finite := ((finite_range _).union (finite_range _)).union (finite_range _)
  let _ := fin.fintype
  let l : E → T := fun e ↦ ⟨_,.inl (.inl (mem_range_self e))⟩
  let r : E → T := fun e ↦ ⟨_,.inl (.inr (mem_range_self e))⟩
  let y : Gleams n → T := fun i ↦ ⟨_,.inr (mem_range_self i)⟩
  exact ⟨T,inferInstance,l,r,y,Subtype.val,_,H.restrict Subtype.val_injective rfl rfl rfl⟩

end Rings

end GroupOptimization.GeneralDeltaIP.Astra.Disk
