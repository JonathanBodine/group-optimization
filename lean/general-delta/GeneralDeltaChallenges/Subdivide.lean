import GeneralDeltaChallenges.CopyStep

/-!
# Subdividing a measurement

A private pair of opposite literals allows the original measurement
to be written as two independent readings with the prescribed sum.
No adjacency joins two private literals.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

def Mirror.Subdivision {V U : Type} (G : Mirror V) (J : Mirror U) (f : V → U) : Prop :=
  Function.Injective f ∧ (∀ v, f (G.rev v) = J.rev (f v)) ∧
    (∀ u v, J.adj (f u) (f v) → G.adj u v) ∧
    (∀ x y, x ∉ Set.range f → J.adj x y → y ∈ Set.range f) ∧
    ∀ x, x ∉ Set.range f → ∀ u v, J.adj x (f u) → J.adj x (f v) → u = v ∨ G.adj u v

def SubdivisionPacking : Prop :=
  ∀ {V U : Type} [Fintype V] [Fintype U] (G : Mirror V) (J : Mirror U) (f : V → U),
    G.Subdivision J f → ∀ q, G.Pack univ q → J.Pack univ q

namespace Wiring

def divide {V : Type} {N : ℕ} (D : Wiring V N) (i : Fin N) : Wiring (V ⊕ Bool) (N+1) where
  rev := Sum.map D.rev Bool.not
  inv := by
    rintro (v|b)
    · exact congrArg Sum.inl (D.inv v)
    cases b <;> rfl
  base := .inl D.base
  fixed := congrArg Sum.inl D.fixed
  src := Fin.cons (.inl (D.src i)) (fun j ↦ if j = i then .inr true else .inl (D.src j))
  dst := Fin.cons (.inr true) (fun j ↦ .inl (D.dst j))

end Wiring

def DivideGraph : Prop :=
  ∀ {V : Type} {N : ℕ} (D : Wiring V N) (i : Fin N),
    D.graph.Subdivision (D.divide i).graph Sum.inl

def DivideGround : Prop :=
  ∀ {V : Type} {N A : ℕ} (D : Wiring V N) (i : Fin N), D.Grounded A →
    (D.divide i).Grounded (2*A+1)

def DivideSpace : Prop :=
  ∀ {V : Type} {N h : ℕ} (D : Wiring V N) (T : Matrix (Fin h) (Fin N) ℤ)
    (B : Finset (Fin N)), D.Represents T B → ∀ i : Fin N, i ∉ B →
      (D.divide i).Represents (T.submatrix id (Fin.cons i id))
        (univ.filter fun j ↦ (Fin.cons i id : Fin (N+1) → Fin N) j ∈ B)

end GroupOptimization.GeneralDeltaIP.Gain
