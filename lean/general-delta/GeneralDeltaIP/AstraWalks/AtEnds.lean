import GeneralDeltaIP.AstraWalks.Stripe

/-! # All objects on a walk with an endpoint on the chosen side are kept -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
variable [Fintype I] [Fintype P] {d : Bool}

omit [Fintype I] [Fintype P] in
theorem throughout {U : Type} {L : List U} {x : U} {E : U → U → Prop}
    (A : U → Prop) (B : U → Prop) (a : L.head? = some x) (h : L.IsChain E)
    (b : ∀ y ∈ L, B y) (fwd : ∀ y z, A y → E y z → B z → A z) (v : A x) :
    ∀ y ∈ L, A y := by
  induction L generalizing x with
  | nil => simp
  | cons y L ih =>
    obtain rfl : y = x := Option.some.inj a
    simp only [List.forall_mem_cons]
    refine ⟨v,?_⟩
    cases L with
    | nil => simp
    | cons z L =>
      obtain ⟨e,t⟩ := List.isChain_cons_cons.mp h
      exact ih rfl t (fun _ m ↦ b _ (List.mem_cons_of_mem _ m)) (fwd _ _ v e (b _ (by simp)))

omit [Fintype I] [Fintype P] in
theorem reverse_walk (a : portWalk f p i j L) :
    portWalk f p j i (L.reverse.map mate) := by
  obtain ⟨l,r,m⟩ := a
  refine ⟨by simp [r]; rfl,by simp [l]; rfl,?_⟩
  rw [List.isChain_map,List.isChain_reverse]
  exact m.imp (fun _ _ e ↦ step_back e)

theorem from_side (a : portWalk f p i j L) (u : side i = d)
    (m : ∀ x ∈ L, ¬ through f p X x.1) : ∀ x ∈ L, head f p side d X x := by
  refine throughout (head f p side d X) (fun x ↦ ¬ through f p X x.1) a.1 a.2.2 m ?_ ?_
  · exact fun _ _ t e n ↦ .step t e (fun k ↦ n (mem_filter.mp k).2)
  exact side_source u (m _ (List.mem_of_mem_head? a.1))

theorem no_same (h : separated f p side d X)
    (a : portWalk f p i j L) (m : ∀ x ∈ L, ¬ through f p X x.1) :
    ¬ (side i = d ∧ side j = d) :=
  fun z ↦ h j z.2 (from_side a z.1 m _ (List.mem_of_mem_getLast? a.2.1))

theorem crossing (a : portWalk f p i j L) (m : ∀ x ∈ L, ¬ through f p X x.1)
    (u : side i = d ∨ side j = d) (x) (b : x ∈ L) :
    x.1 ∉ dropSet f p side d X := by
  rcases u with u|u
  · exact taken (from_side a u m x b)
  have r : ∀ y ∈ L.reverse.map mate, ¬ through f p X y.1 := by
    intro y hy
    obtain ⟨z,w,rfl⟩ := List.mem_map.mp hy
    exact m z (List.mem_reverse.mp w)
  exact taken (x := mate x) (from_side (reverse_walk a) u r _
    (List.mem_map.mpr ⟨x,List.mem_reverse.mpr b,rfl⟩))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports