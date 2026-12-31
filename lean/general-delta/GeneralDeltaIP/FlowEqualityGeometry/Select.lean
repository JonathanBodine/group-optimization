import GeneralDeltaIP.FlowEqualityGeometry.Choice

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

abbrev Paint (G : Type) [AddCommGroup G] := Bool ⊕ AddSubgroup G × G × G

variable [Fintype G] [Fintype I] [Fintype V] {M : Rack f γ R h l t}
    {H : AddSubgroup G} {b L : ℕ}

omit [Fintype V] [Fintype I] in
private theorem card (bound : Fintype.card G ≤ h) : Fintype.card (Paint G) ≤ colors h := by
  have sub : Fintype.card (AddSubgroup G) ≤ 2^h := by
    apply (Fintype.card_le_of_injective (fun D : AddSubgroup G ↦ (D : Set G))
      SetLike.coe_injective).trans
    rw [Fintype.card_set]
    exact Nat.pow_le_pow_right (by decide) bound
  simp only [Paint,colors,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod]
  exact Nat.add_le_add_left (Nat.mul_le_mul sub (Nat.mul_le_mul bound bound)) _

/-- Either a detection test fails simultaneously on three candidates, or a single
kind of switch fails on three. The latter failure may charge further deletions. -/
theorem select
    (pack : (lift (Set.range f)).Pack univ p) (bound : Fintype.card G ≤ h)
    (keep : Stays f γ R H l) (rich : enough t L (colors h))
    (lb : b ≤ L) (small : 3*L ≤ l) (neg : ¬ Goal f γ R H p h b)
    (Stop : Fin t → Finset V → Bool → Prop)
    (amplify : ∀ i (X : Finset V), X.card ≤ b → ∀ d, ¬ M.Turns i X d →
      ∃ Y : Finset V, Y.card ≤ L ∧ Stop i Y d) :
    ∃ (B : Batch M) (d : Bool), ∀ j, Stop (B.idx j) (B.X j) d := by
  let P : Fin t → Finset V → Paint G → Prop := fun i X ↦ Sum.elim
    (Stop i X) (fun q ↦ M.Test i X H q.1 q.2.1 q.2.2)
  have each (i) : ∃ X : Finset V, X.card ≤ L ∧ ∃ d, P i X d := by
    have notgood : ¬ Pass f γ R (M.bulk i) (M.port i) b H :=
      fun ok ↦ neg (Stub.finish pack (M.link i) ok)
    obtain ⟨X,hX⟩ := not_forall.mp notgood
    obtain ⟨sz,failure⟩ := not_imp.mp hX
    by_cases no : ∃ d, ¬ M.Turns i X d
    · obtain ⟨d,hd⟩ := no
      obtain ⟨Y,sy,h⟩ := amplify i X sz d hd
      exact ⟨Y,sy,.inl d,h⟩
    push Not at no
    have sz' : X.card ≤ l := by omega
    obtain ⟨a,left⟩ := Rack.entry sz' (no true)
    obtain ⟨c,right⟩ := Rack.entry sz' (no false)
    have miss := fun h ↦ failure ⟨fun d ↦ Rack.turn_trip sz' (no d),h⟩
    obtain ⟨D,bad⟩ := not_forall.mp miss
    obtain ⟨one,bad⟩ := not_imp.mp bad
    obtain ⟨two,neg⟩ := not_imp.mp bad
    exact ⟨X,sz.trans lb,.inr (D,a,c),show M.Test i X H D a c from
      ⟨neg,left,right,one,two⟩⟩
  obtain ⟨B,d,h⟩ := triple (M := M) rich (card bound) small P each
  rcases d with d|⟨D,a,c⟩
  · exact ⟨B,d,h⟩
  exact (B.obstruction (D := D) (a := a) (b := c) keep h).elim

theorem wrapGoal (pack : (lift (Set.range f)).Pack univ p)
    (bound : Fintype.card G ≤ h) (keep : Stays f γ R H l)
    (rich : enough t b (colors h)) (small : 3*b ≤ l) (wrap : M.Wrap) :
    Goal f γ R H p h b := by
  by_contra neg
  obtain ⟨B,d,h⟩ := select (M := M) pack bound keep rich le_rfl small neg
    (fun i X d ↦ ¬ M.Turns i X d) (fun _ X sz _ h ↦ ⟨X,sz,h⟩)
  exact B.wrapped keep wrap d h

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
