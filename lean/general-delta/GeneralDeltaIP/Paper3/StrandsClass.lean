import GeneralDeltaIP.Paper3.StrandsDual

/-!
# Uniform and grid exclusions under contraction, restriction and duality
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type} [Fintype E] {U : Rank E}
    {S T X Y Z C D F A B P Q H J : Set E} {x y e : E} {t q : ℕ}


theorem first_last (e : Grid.Edge t) : first e ≠ last e := by
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> simp [first,last,Fin.ext_iff]

theorem not_close_empty (e : Grid.Edge t) : ¬ GridClosure t ∅ e := by
  intro h
  have hl := (h {first e} (by simp)).mp rfl
  exact first_last e (Eq.symm hl)

theorem center_empty (U : Rank E) : rk (center U ∅) = U.rk := by
  funext X
  simpa using pin_rank U ∅ X

theorem Avoids.now (h : Avoids t q U.rk) :
    (∀ X, Simple U.rk X → U.rk X ≤ 2 → X.ncard ≤ q+1) ∧
    ¬ ∃ f, GridOn U.rk t f := by
  simpa only [center_empty] using
    (show (∀ X, Simple (rk (center U ∅)) X → rk (center U ∅) X ≤ 2 → X.ncard ≤ q+1) ∧
       ¬ ∃ f, GridOn (rk (center U ∅)) t f from h ∅)

theorem Avoids.pin (h : Avoids t q U.rk) (C : Set E) :
    Avoids t q (rk (center U C)) := by
  intro D
  rw [show contractRank (rk (center U C)) D = rk (center U (D ∪ C)) from
    congrArg Rank.rk (center_union U C D)]
  exact h _

theorem Avoids.mask (h : Avoids t q U.rk) (S : Set E) :
    Avoids t q (fun X ↦ U.rk (X ∩ S)) := by
  intro D
  let V := center U (D ∩ S)
  rw [show contractRank (fun X ↦ U.rk (X ∩ S)) D = fun X ↦ V.rk (X ∩ S) by
    funext X
    change U.rk ((X ∪ D) ∩ S) - _ = U.rk (X ∩ S ∪ D ∩ S) - _
    rw [Set.union_inter_distrib_right]]
  have old := (h.pin (D ∩ S)).now
  have live {i : E} (pos : V.rk ({i} ∩ S) ≠ 0) : i ∈ S := by
    by_contra off
    exact pos (by rw [show {i} ∩ S = ∅ by ext j; simp; rintro rfl; assumption,empty_rank])
  have read {X : Set E} (sub : X ⊆ S) : V.rk (X ∩ S) = V.rk X := by
    rw [Set.inter_eq_self_of_subset_left sub]
  constructor
  · intro X hx le
    have sub : X ⊆ S := fun i hi ↦ live ((hx.1 i hi).trans_ne (by decide))
    refine old.1 X ⟨fun i hi ↦ ?_,fun i hi j hj ne ↦ ?_⟩ ((read sub).symm.le.trans le)
    · rw [← read (Set.singleton_subset_iff.mpr (sub hi))]
      exact hx.1 i hi
    rw [← read (Set.insert_subset (sub hi) (Set.singleton_subset_iff.mpr (sub hj)))]
    exact hx.2 i hi j hj ne
  rintro ⟨f,inj,spec⟩
  have sub (i) : f i ∈ S := by
    apply live
    have g := (spec ∅ i).not.mpr (not_close_empty i)
    simpa using g
  apply old.2
  refine ⟨f,inj,?_⟩
  intro X e
  have inc : f '' X ⊆ S := by rintro _ ⟨i,_,rfl⟩; exact sub i
  rw [← read inc,← read (Set.insert_subset (sub e) inc)]
  exact spec _ _

def ClassOn (t q : ℕ) (U : Rank E) (G : Set E) :=
  Avoids t q U.rk ∧ Avoids t q (rk (dual U G))

theorem ClassOn.restrict (h : ClassOn t q U S) (sub : T ⊆ S) :
    ClassOn t q U T := by
  refine ⟨h.1,?_⟩
  rw [dual_restrict U sub]
  exact h.2.pin _

theorem ClassOn.pin (h : ClassOn t q U S) (sub : C ⊆ S) :
    ClassOn t q (center U C) (S \ C) := by
  refine ⟨h.1.pin _,?_⟩
  rw [show rk (dual (center U C) (S \ C)) = _ from funext (dual_pin U sub)]
  exact h.2.mask _

theorem ClassOn.flip (h : ClassOn t q U S) :
    ClassOn t q (dual U S) S := by
  refine ⟨h.2,?_⟩
  rw [show rk (dual (dual U S) S) = fun X ↦ U.rk (X ∩ S) by
    funext X; rw [dual_twice,Set.inter_comm]]
  exact h.1.mask _

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
