import GeneralDeltaIP.AstraWalks.Presence
import GeneralDeltaIP.AstraWalks.ViaLink
import GeneralDeltaIP.AstraWalks.TrimVars
import GeneralDeltaIP.AstraWalks.Marked

/-! # The support of a transition expansion -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Rational
variable {O : Finset (I ⊕ P)}

variable [Fintype I] [Fintype P]

theorem regularInv (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) (x y : Node I P) :
    regular (transitions f p) ((T f p γ χ)⁻¹ x y) := by
  have eq : transitions f p = affected f p univ := by
    ext a
    constructor
    · rintro ⟨e,rfl⟩
      exact ⟨e,rfl,.inl (mem_univ _)⟩
    rintro ⟨e,rfl,_⟩
    exact ⟨e,rfl⟩
  rw [eq]
  obtain ⟨a,b,n,h,_⟩ := replacement f p γ χ univ x y
  exact ⟨a,b,n,h⟩

theorem throughDerivative (d : Diff (Link f p) ℂ) (hd : Partial d)
    (e : Transition f p) (h : d (.inl e) ((T f p γ χ)⁻¹ x y) ≠ 0) :
    Through f p (mate x) y e := by
  have t := reaches (d (.inl e)) (T f p γ χ) (unit_T _ _ _ _)
    _ _ _ (partial_generic (variation hd) (dirs f p) (twist (toll f p γ) χ) (.inl e)) h
  apply throughLink
  rcases t with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨support_inv a,by simpa [rightEnd,dirs,mate_twice] using support_inv b⟩
  exact .inr ⟨by simpa [rightEnd,dirs,mate_twice] using support_inv a,support_inv b⟩

theorem walkExpansion : WalkExpansion := by
  intro V I P G _ _ _ f p γ χ M A
  refine ⟨regularInv f p γ χ,?_⟩
  intro i y
  constructor
  · intro n
    by_contra h
    exact n (walkOf (support_inv (f := f) (p := p) (γ := γ) (χ := χ) (x := leaf i) (y := y) h))
  intro d hd R
  have m := (R.atZero _).mpr (regularInv f p γ χ (leaf i) y)
  exact ⟨m,fun e h ↦ throughDerivative (γ := γ) (χ := χ) (x := leaf i) (y := y)
    d hd e (positiveTerm R ⟨_,m⟩ ⟨.inl e,e,rfl⟩ h)⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports