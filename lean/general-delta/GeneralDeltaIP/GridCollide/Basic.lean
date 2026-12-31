import GeneralDeltaChallenges.GridFamilies
import GeneralDeltaIP.GridGoodFlat.Results

/-! # Distinct flats with the same image under contraction

The projected hull of a flat avoiding a label is obtained by adjoining
that label. Its rank in the original space is one larger.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F : Set (Set E)} {e : E}
  {P Q : Set E} {j : ℕ}

theorem overFlat_bounds (hp : P ∈ overFlat U F e Q) : e ∈ Q ∧ P ⊆ Q := by
  rw [← hp.2.2, hull_center]
  exact ⟨sub_hull U _ (.inr rfl), fun _ h ↦ sub_hull U _ (.inl h)⟩

namespace Collision

theorem rise (hp : Flat U P) (out : e ∉ P) :
    rk U (P ∪ {e}) = rk U P + 1 := by
  rw [← Outside.pin_rank, hp.rank_project out Set.Subset.rfl, rank_one_iff.mpr]
  exact fun h ↦ out (hp.contains_hull (Set.empty_subset _) h)

theorem above_of_many (level : Level U j F) (many : 2 ≤ (overFlat U F e Q).ncard) :
    Q ∈ above U j F := by
  have two : ¬ (overFlat U F e Q).Subsingleton :=
    fun one ↦ (Nat.not_lt_of_ge (Set.ncard_le_one_iff_subsingleton.mpr one)) many
  obtain ⟨P,hp,R,hr,ne⟩ := Set.not_subsingleton_iff.mp two
  obtain ⟨eq,sub⟩ := overFlat_bounds hp
  refine ⟨?_,?_,P,hp.1,R,hr.1,ne,sub,(overFlat_bounds hr).2,?_⟩
  · rw [← hp.2.2, hull_center]
    exact flat_hull _ _
  · obtain ⟨flat,rank⟩ := level P hp.1
    rw [← hp.2.2, hull_center, rank_hull, rise flat hp.2.1, rank]
  · exact fun cover ↦ (cover eq).elim hp.2.1 hr.2.1

theorem over_of_mem (level : Level U j F) (flat : Flat U Q) (rank : rk U Q = j+1)
    (hp : P ∈ F) (sub : P ⊆ Q) (inside : e ∈ Q) (out : e ∉ P) :
    P ∈ overFlat U F e Q := by
  refine ⟨hp,out,?_⟩
  rw [hull_center]
  apply flat.hull_eq_of_rank (Set.union_subset sub (Set.singleton_subset_iff.mpr inside))
  rw [rise (level P hp).1 out, (level P hp).2, rank]

end Collision

theorem collide : Collide := by
  intro E _ U j F D level simple Q
  constructor
  · rintro ⟨flat,rank,P,hp,R,hr,ne,sub,sub',miss⟩
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp miss
    have live : ¬ ∀ x ∈ U, x a = 0 := by
      intro zero
      exact out (.inl ((level P hp).1.contains_hull Set.Subset.rfl
        ((mem_hull U P a).mpr fun x hx ↦ zero x hx.1)))
    obtain ⟨e,he,same⟩ := (simple.cover a).resolve_left live
    have iff (S : Set E) (fs : Flat U S) : a ∈ S ↔ e ∈ S := by
      have eq := hull_singleton_eq same
      constructor
      · intro h
        exact fs.contains_hull (Set.singleton_subset_iff.mpr h)
          (eq.symm.subset (sub_hull U {e} rfl))
      · intro h
        exact fs.contains_hull (Set.singleton_subset_iff.mpr h)
          (eq.subset (sub_hull U {a} rfl))
    have inside := (iff Q flat).mp ha
    have left := Collision.over_of_mem level flat rank hp sub inside
      (fun h ↦ out (.inl ((iff P (level P hp).1).mpr h)))
    have right := Collision.over_of_mem level flat rank hr sub' inside
      (fun h ↦ out (.inr ((iff R (level R hr).1).mpr h)))
    refine ⟨e,he,?_⟩
    by_contra! small
    exact ne (Set.ncard_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ small) left right)
  · rintro ⟨e,_,many⟩
    exact Collision.above_of_many level many

end GroupOptimization.GeneralDeltaIP.Grid
