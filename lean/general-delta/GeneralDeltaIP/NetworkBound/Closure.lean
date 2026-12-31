import GeneralDeltaIP.NetworkBound.Groups
import GeneralDeltaIP.NetworkBound.Ordered
import GeneralDeltaIP.Connections.Results

/-! # Closing a nonempty group of selected tracks

Any order increasing on nontrivial connections would increase both
on an exterior pair and on the interior track back to an outgoing
terminal in the same group. A maximum rules this out.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Wiring

open Finset Matrix Module Cap
open scoped Classical

open Relation DirectedPaths

variable {I V : Type} {f : I → Dart V} {D : Digraph (State V)}
    {W A B : Set V} {x y z : State V} {w m n k p q : ℕ}
    {τ : Terminals V w} {M : Ports m w} {a : Bool → Fin (8*k) → Fin w}
    {X : Fin m → Set V} {Y : Fin (8*k) → Set V} {l r : ℕ}

theorem outside_jump (sel : Selection M a) (out : OutsidePairs f W τ M X)
    (sep : Separated τ) (Y : Fin (8*k) → Set V) {j} (hj : inLane a l j) :
    ∃ j', inLane a l j' ∧ τ j ≠ mate (τ j') ∧
      Connect f (group a M X Y l) (τ j) (mate (τ j')) := by
  have cov : ∃ t, M t = j := by
    obtain ⟨i,_,eq⟩ := hj
    obtain ⟨t,p⟩ := sel.covered j.1 i
    exact ⟨t,by rw [p,eq]⟩
  obtain ⟨⟨t,d⟩,rfl⟩ := cov
  have base := (same_label sel t d).mpr hj
  refine ⟨M (t,!d),(same_label sel t _).mp base,?_,?_⟩
  · intro eq
    have key := congrArg Prod.fst eq
    have bad : (t,d) = (t,!d) := M.injective (sep key)
    cases d <;> simp at bad
  have path := (out.step t).mono (B := group a M X Y l) (fun _ h ↦ Or.inl ⟨t,base,h⟩)
  cases d
  · exact path
  simpa only [Bool.not_true,mate_twice] using path.flip

theorem internal_jump (sep : Separated τ)
    (steps : ∀ i, Connect f (Y i) (mate (τ (false,a false i))) (τ (true,a true i)))
    (M : Ports m w) (X : Fin m → Set V) {j} (hj : inLane a l j) :
    ∃ j', inLane a l j' ∧ mate (τ j) ≠ τ j' ∧
      Connect f (group a M X Y l) (mate (τ j)) (τ j') := by
  obtain ⟨d,j⟩ := j
  obtain ⟨i,li,eq⟩ := hj
  change a d i = j at eq
  subst j
  refine ⟨(!d,a (!d) i),⟨i,li,rfl⟩,?_,?_⟩
  · intro eq
    have key := congrArg Prod.fst eq
    have bad : (d,a d i) = (!d,a (!d) i) := sep key
    cases d <;> simp at bad
  have path := (steps i).mono (B := group a M X Y l) (fun _ h ↦ Or.inr ⟨i,li,h⟩)
  cases d
  · exact path
  simpa only [Bool.not_true,mate_twice] using path.flip

theorem closed_group [Fintype V] (sel : Selection M a) (out : OutsidePairs f W τ M X)
    (sep : Separated τ)
    (steps : ∀ i, Connect f (Y i) (mate (τ (false,a false i))) (τ (true,a true i)))
    (j : Fin k) :
    ∃ S : Finset V, (S : Set V) ⊆ group a M X Y j.val ∧ SiteCycle f S := by
  by_contra! empty
  obtain ⟨t,ord⟩ := order_connections empty
  let labels := univ.filter fun q ↦ inLane a j.val q
  obtain ⟨i,hi⟩ := lane_covers j
  have nonempty : labels.Nonempty := ⟨(false,a false i),mem_filter.mpr ⟨mem_univ _,i,hi,rfl⟩⟩
  obtain ⟨v,hv,high⟩ := labels.exists_max_image (t ∘ τ) nonempty
  obtain ⟨w,hw,ne,p⟩ := outside_jump sel out sep Y (mem_filter.mp hv).2
  obtain ⟨u,hu,ne',q⟩ := internal_jump sep steps M X hw
  exact ((ord p ne).trans (ord q ne')).not_ge (high u (mem_filter.mpr ⟨mem_univ _,hu⟩))

end GroupOptimization.GeneralDeltaIP.Flow.Wiring
