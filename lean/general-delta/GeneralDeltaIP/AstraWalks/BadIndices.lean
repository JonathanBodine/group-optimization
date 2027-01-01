import GeneralDeltaIP.AstraWalks.AnchorTerm

/-! # Selecting usable boxes or sufficiently many obstructed boxes -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Anchor
open AstraWalks.Returns.Mosaic Cuts
variable {O : Box r w} {i t u : Fin r} {j k : Fin w} {τ L N : ℕ} {pos : 0 < r}
  {T B : Finset (State V)} {side : Bool}


variable {c d : ℕ}

theorem chooseWith {R : Fin n → Prop} [DecidablePred R] (h : c ≤ (univ.filter R).card) :
    ∃ e : Fin c ↪ Fin n, ∀ i, R (e i) := by
  obtain ⟨S,m,k⟩ := exists_subset_card_eq h
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = c by simpa using k)).symm
  exact ⟨⟨fun i ↦ (e i).val,fun _ _ h ↦ e.injective (Subtype.ext h)⟩,
    fun i ↦ (mem_filter.mp (m (e i).property)).2⟩

theorem subsequence {B : Fin n → Box r w} (p : Separated B l τ τ) (e : Fin c ↪ Fin n) :
    Separated (B ∘ e) l τ τ :=
  ⟨fun i ↦ p.1 (e i),fun _ _ d ↦ p.2 (e.injective.ne d)⟩

theorem dichotomy (F : Mosaic D r w) (f : I → Dart V) (pos : 0 < r) (m : ℕ)
    (num : c+N ≤ d) (hl : 0 < l) (hr : 2*τ + 3*l*d ≤ r) (hw : 3*l*d ≤ w) :
    (∃ B : Fin c → Box r w, Separated B l τ τ ∧ ∀ i, Usable F pos f (B i) m) ∨
    (∃ Z : Fin N → Box r w, Separated Z l τ τ ∧ ∀ i,
      (∃ j, (Z i).standard l τ j) ∧ ¬ Usable F pos f (Z i) m) := by
  obtain ⟨B,p,t⟩ := boxes l d hl hr hw
  let R (i : Fin d) := Usable F pos f (B i) m
  by_cases h : c ≤ (univ.filter R).card
  · obtain ⟨e,u⟩ := chooseWith h
    exact Or.inl ⟨_,subsequence p e,u⟩
  have y := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) R
  rw [card_univ,Fintype.card_fin] at y
  obtain ⟨e,u⟩ := chooseWith (c := N) (R := fun i ↦ ¬R i) (by
    omega)
  exact Or.inr ⟨_,subsequence p e,fun i ↦ ⟨⟨_,t (e i)⟩,u i⟩⟩

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
