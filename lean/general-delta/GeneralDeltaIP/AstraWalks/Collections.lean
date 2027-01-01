import GeneralDeltaIP.AstraWalks.AtEnds

/-! # Balance leaves only crossing walks -/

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
theorem balanced_cross {n : ℕ} {u v : Fin n → P}
    (h : balanced side u v) (a : ∀ k, ¬ (side (u k) = d ∧ side (v k) = d)) :
    ∀ k, side (u k) = d ∨ side (v k) = d := by
  let w (k) := (side (u k)).toNat + (side (v k)).toNat
  have e : ∑ k, w k = ∑ _ : Fin n, 1 := by simpa [w,balanced] using h
  cases d
  · have l (k) (_ : k ∈ univ) : 1 ≤ w k := by
      specialize a k
      cases p : side (u k) <;> cases q : side (v k) <;> simp [w,p,q] at *
    intro k
    have t := (sum_eq_sum_iff_of_le l).mp e.symm k (mem_univ _)
    cases p : side (u k) <;> cases q : side (v k) <;> simp [w,p,q] at t ⊢
  have l (k) (_ : k ∈ univ) : w k ≤ 1 := by
    specialize a k
    cases p : side (u k) <;> cases q : side (v k) <;> simp [w,p,q] at *
  intro k
  have t := (sum_eq_sum_iff_of_le l).mp e k (mem_univ _)
  cases p : side (u k) <;> cases q : side (v k) <;> simp [w,p,q] at t ⊢

omit [Fintype I] [Fintype P] in
theorem through_union {Y : Finset V} (u : I ⊕ P) :
    through f p (X ∪ Y) u ↔ through f p X u ∨ through f p Y u := by
  cases u <;> simp [through]; tauto

theorem keeps_side (h : separated f p side d X) :
    keeps f p side X (dropSet f p side d X) := by
  constructor
  · intro o a
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨x,rfl,t⟩
    exact safe_of t a
  intro Y n u v Q z a m
  have b (k) (x) (l : x ∈ Q k) := not_or.mp (mt (through_union _).mpr (m k x l))
  have n (k) (x) (l : x ∈ Q k) := (b k x l).1
  have e := balanced_cross z (fun k ↦ no_same h (a k) (n k))
  exact fun k x l ↦ ⟨crossing (a k) (n k) (e k) x l,(b k x l).2⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports