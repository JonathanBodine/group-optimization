import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.ReadingInPotentialsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

section

variable {m : ℕ} {R C S T : Type} [Fintype R] [Fintype T]

def forbiddenSystems_aux_fields (P : Data R C S T) (p : BottomEnds R T)
    (V : R → Fin m → Prop) (H : C → Fin (m+1) → Prop)
    (x : R → ZMod 2) (z : T → ZMod 2) (w : ℕ → R → ZMod 2) : Prop :=
  w 0 = p (x,z) ∧ w m = p (x,z) + x ∧
  (∀ i u, V i u → w u.val i = w (u.val+1) i) ∧
  ∀ c l, H c l → ϑ P p x z c + (w l.val ᵥ* P.jump) c = 0

private def forbiddenSystems_aux_prefix (ξ : Increments m R) (k : ℕ) :=
  ∑ u : Fin m, if u.val < k then ξ u else 0

omit [Fintype R] in
private theorem forbiddenSystems_aux_next (ξ : Increments m R) (u : Fin m) :
    forbiddenSystems_aux_prefix ξ (u.val+1) = forbiddenSystems_aux_prefix ξ u.val + ξ u := by
  unfold forbiddenSystems_aux_prefix
  rw [show ξ u = ∑ v : Fin m, if v = u then ξ v else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> first | omega | simp_all

/-- The totals and interior potentials parametrise all increments bijectively.
It suffices to have one free vertical edge after substitution of the copies. -/
theorem forbiddenSystems_aux_potentials [Fintype C] [Fintype S]
    (P : Data R C S T) (good : Admissible P) (p : BottomEnds R T)
    (V : R → Fin m → Prop) (H : C → Fin (m+1) → Prop) (free : ∃ i u, ¬V i u)
    (sol : ∀ z, ∃ x w, forbiddenSystems_aux_fields P p V H x z w ∧ x ᵥ* P.YIn = 0 ∧
      ∀ y v, forbiddenSystems_aux_fields P p V H y z v → ∀ k ≤ m, v k = w k) : False := by
  have zero (ξ : Increments m R) : forbiddenSystems_aux_prefix ξ 0 = 0 := by
    simp [forbiddenSystems_aux_prefix]
  have last (ξ : Increments m R) : forbiddenSystems_aux_prefix ξ m = totals ξ := by
    simp [forbiddenSystems_aux_prefix, totals]
  have readEq (ξ : Increments m R) z c (l : Fin (m+1)) :
      ρ P ξ z c l = ϑ P p (totals ξ) z c +
        ((p (totals ξ,z) + forbiddenSystems_aux_prefix ξ l.val) ᵥ* P.jump) c := by
    rw [forbiddenSystems_aux_read P p]
    simp only [vecMul, dotProduct, forbiddenSystems_aux_prefix, φ, mul_comm]
  let D : Finset (Equation m R C) :=
    Finset.univ.filter (Sum.elim (fun a ↦ V a.1 a.2) (fun b ↦ H b.1 b.2))
  have iff z ξ : Solves P D z ξ ↔ (∀ i u, V i u → ξ u i = 0) ∧
      ∀ c l, H c l → ρ P ξ z c l = 0 := by
    constructor
    · exact fun h ↦ ⟨fun i u e ↦ h (.inl (i,u)) (by simp [D,e]),
        fun c l e ↦ h (.inr (c,l)) (by simp [D,e])⟩
    rintro ⟨v,h⟩ (⟨i,u⟩ | ⟨c,l⟩) e
    · exact v i u (Finset.mem_filter.mp e).2
    · exact h c l (Finset.mem_filter.mp e).2
  obtain ⟨i,u,miss⟩ := free
  apply forbiddenSystems_aux_finite P good D ⟨(i,u),by simp [D,miss]⟩
  · intro ξ hξ
    obtain ⟨pins,reads⟩ := (iff _ _).mp hξ
    let w := fun k ↦ p (totals ξ,0) + forbiddenSystems_aux_prefix ξ k
    have works : forbiddenSystems_aux_fields P p V H (totals ξ) 0 w := by
      refine ⟨by simp [w,zero], by simp [w,last], ?_, ?_⟩
      · intro i u h
        simp [w,forbiddenSystems_aux_next,pins i u h]
      intro c l h
      exact (readEq ξ 0 c l).symm.trans (reads c l h)
    have null : forbiddenSystems_aux_fields P p V H 0 0 0 := by
      have zp : p (0,0) = 0 := map_zero p
      simp [forbiddenSystems_aux_fields,ϑ,zp]
    obtain ⟨x,v,_,_,only⟩ := sol 0
    have vanish (k) (hk : k ≤ m) : w k = 0 :=
      (only _ _ works k hk).trans (only _ _ null k hk).symm
    funext u
    have step : w (u.val+1) = w u.val + ξ u := by
      simp only [w,forbiddenSystems_aux_next,add_assoc]
    rw [vanish _ u.isLt,vanish _ u.isLt.le,zero_add] at step
    exact step.symm
  intro z
  obtain ⟨x,w,⟨start,stop,pins,reads⟩,out,_⟩ := sol z
  let ξ : Increments m R := fun u ↦ w (u.val+1) - w u.val
  have tel (k : ℕ) (hk : k ≤ m) : forbiddenSystems_aux_prefix ξ k = w k - w 0 := by
    induction k with
    | zero => rw [zero,sub_self]
    | succ k ih =>
      rw [forbiddenSystems_aux_next ξ ⟨k,hk⟩, ih (by omega)]
      dsimp only [ξ]
      abel
  have sum : totals ξ = x := by
    rw [← last, tel _ le_rfl, start, stop, add_sub_cancel_left]
  refine ⟨ξ,(iff _ _).mpr ⟨fun i u h ↦ sub_eq_zero.mpr (pins i u h).symm,?_⟩,sum.symm ▸ out⟩
  intro c l h
  rw [readEq,sum,tel _ (Nat.le_of_lt_succ l.isLt),← start,add_sub_cancel]
  exact reads c l h

end
end GroupOptimization.DeltaModularIP
end
