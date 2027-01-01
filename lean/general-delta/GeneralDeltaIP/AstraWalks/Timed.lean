import GeneralDeltaIP.AstraWalks.Recover

/-! # Every lightest linkage has antisymmetric times, including ties -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts

open GeneralDeltaIP.Flow DirectedPaths Finset FenceClosure FenceTraversals Marks
open scoped Classical

variable {V I : Type} {f : I → Dart V} {X A : Finset V} {x y z : State V}
  {Ω : Finset V → Finset (State V)} {S : Finset (State V)} {L : List (State V)}
  {d q n F : ℕ} {D H : Digraph (State V)} {r b k w s m : ℕ} {P : Linkage D n} {Q : Linkage D r}

variable [Fintype V]

theorem optimum (d : Displays f D) (e : Displays f H) (a : Lightest S H P) :
    ∃ u : State V → ℤ, (∀ ⦃x y⦄, Edge D x y → u x + u y ≤ 2 * Prices.fare H x y) ∧
      ∀ x y, LinkCover.Next P x y → u x + u (mate y) = 2 * Prices.fare H x (mate y) := by
  obtain ⟨τ,b,move⟩ := complete P
  have okτ (a' : Aug V n) := Move.permitted a.1 a.2.1 ((move a' (τ a')).mpr rfl)
  have perm : Set.BijOn τ (↑(univ : Finset (Aug V n))) (↑(univ : Finset (Aug V n))) := by
    rw [coe_univ]
    exact Set.bijOn_univ.mpr b
  have cov : Covers (Permit (n := n) D S) univ := ⟨τ,perm,fun a _ ↦ okτ a⟩
  obtain ⟨σ,u,bij,edge,le,tight⟩ := symmetricAssignment _ _ (fun _ _ ↦ permit_symm d)
    (price H) (price_symm e) cov
  have bb : Function.Bijective σ := by rw [coe_univ,Set.bijOn_univ] at bij; exact bij
  obtain ⟨L,l,r,cost⟩ := recover H bb (fun a ↦ edge a (mem_univ _))
  have cheap := (a.2.2 L l r).trans cost
  rw [← complete_cost move] at cheap
  have bound (x) (_ : x ∈ univ) : u x + u (τ x) ≤ 2 * price H x (τ x) :=
    le _ (mem_univ _) _ (mem_univ _) (okτ x)
  have eq : ∀ x ∈ univ, u x + u (τ x) = 2 * price H x (τ x) := by
    apply (sum_eq_sum_iff_of_le bound).mp
    refine le_antisymm (sum_le_sum bound) ?_
    calc
      _ ≤ ∑ x, 2 * price H x (σ x) := by
        rw [← mul_sum,← mul_sum]
        exact mul_le_mul_of_nonneg_left cheap (by decide)
      _ = ∑ x, (u x + u (σ x)) := sum_congr rfl fun x hx ↦ (tight x hx).symm
      _ = _ := by rw [sum_add_distrib, Assignment.perm_sum bij u, sum_add_distrib,
        Assignment.perm_sum perm u]
  refine ⟨fun x ↦ u (.inl x),fun x y p ↦ le (.inl x) (mem_univ _) (.inl y) (mem_univ _) p,?_⟩
  intro x y g
  have value := eq (.inl x) (mem_univ _)
  rw [(move _ (.inl (mate y))).mp (by rwa [Move,mate_twice])] at value
  exact value

theorem timed (d : Displays f D) (e : Displays f H) (sub : H ≤ D)
    (a : Lightest S H P) : ∃ u, Timed H u P := by
  obtain ⟨u,le,eq⟩ := optimum d e a
  refine ⟨u,Prices.timetable sub le ?_ ?_⟩
  · intro x y arc
    obtain ⟨g,ne⟩ := LinkCover.next_of_arc arc
    exact ⟨ne,eq x y g⟩
  intro x no
  have h := eq x x (.inl ⟨rfl,fun i hi ↦ no ⟨i,hi⟩⟩)
  rwa [Prices.base,mul_zero] at h

end GroupOptimization.GeneralDeltaIP.AstraWalks.Contacts
