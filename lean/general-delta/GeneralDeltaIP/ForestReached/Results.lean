import GeneralDeltaChallenges.ForestSearch

/-! # Growth from the layers of a bounded graph search -/

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset ForestLift
open scoped Classical

variable {N m : ℕ} (a z : Fin N → Fin m) (F G : Finset (Fin m))

private theorem increasing : Monotone (ball a z F G) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ball,expand]
  exact subset_union_left

private theorem stable : ball a z F G (m+1) = ball a z F G m := by
  have grow (n : ℕ) : ball a z F G (n+1) = ball a z F G n ∨ n ≤ (ball a z F G n).card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      by_cases eq : ball a z F G (n+1) = ball a z F G n
      · left
        exact (ball.eq_2 a z F G (n+1)).trans
          ((congrArg (expand a z F) eq).trans (ball.eq_2 a z F G n).symm)
      right
      have sub := increasing a z F G (Nat.le_succ n)
      exact Nat.succ_le_of_lt ((ih.resolve_left eq).trans_lt
        (card_lt_card (lt_of_le_of_ne sub (Ne.symm eq))))
  rcases grow m with eq|full
  · exact eq
  apply (eq_of_subset_of_card_le (increasing a z F G (Nat.le_succ m)) _).symm
  exact (card_le_univ _).trans ((Fintype.card_fin m).le.trans full)

private theorem predecessor (v : Fin m) (off : v ∉ G) (hv : v ∈ ball a z F G m) :
    (earlier a z F G v).Nonempty := by
  have first (n : ℕ) (h : v ∈ ball a z F G n) :
      ∃ i < n, v ∉ ball a z F G i ∧ v ∈ ball a z F G (i+1) := by
    induction n with
    | zero => exact (off h).elim
    | succ n ih =>
      by_cases prev : v ∈ ball a z F G n
      · obtain ⟨i,lt,rest⟩ := ih prev
        exact ⟨i,by omega,rest⟩
      exact ⟨n,Nat.lt_succ_self _,prev,h⟩
  obtain ⟨i,lt,prev,now⟩ := first m hv
  have hit := now
  rw [ball,expand,mem_union] at hit
  obtain ⟨y,hy,adj⟩ := (mem_filter.mp (hit.resolve_left prev)).2.2
  have mono := increasing a z F G
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,mono lt.le hy,adj,?_⟩⟩
  unfold layer
  apply card_lt_card
  constructor
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _,fun h ↦ ?_⟩
    have le : i ≤ j.val := le_of_not_gt (fun low ↦ prev (mono low.le h))
    exact (mem_filter.mp hj).2 (mono le hy)
  intro sub
  have h := sub (mem_filter.mpr ⟨mem_univ (⟨i,lt⟩ : Fin m),prev⟩)
  exact (mem_filter.mp h).2 hy

theorem reached : Reached := by
  intro N m a z F G dis
  have start (v) (hv : v ∈ G) (n : ℕ) : v ∈ ball a z F G n :=
    increasing a z F G (Nat.zero_le n) hv
  refine ⟨⟨↑(ball a z F G m),parent a z F G,layer a z F G,
    fun v hv ↦ start v hv m,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · have outside (n : ℕ) (v) (hv : v ∈ ball a z F G n) : v ∉ F := by
      induction n with
      | zero => exact fun h ↦ disjoint_left.mp dis h hv
      | succ n ih =>
        rw [ball,expand,mem_union] at hv
        exact hv.elim ih fun h ↦ (mem_filter.mp h).2.1
    exact outside m
  · intro e x y adj hx hy
    change y ∈ ball a z F G m
    rw [← stable a z F G,ball,expand,mem_union]
    refine Or.inr (mem_filter.mpr ⟨mem_univ _,hy,x,hx,e,?_⟩)
    rcases adj with ⟨h,g⟩|⟨h,g⟩
    · exact Or.inr ⟨g,h⟩
    exact Or.inl ⟨g,h⟩
  · intro v h
    rcases h with out|root
    · exact ite_eq_right out
    have lowest : layer a z F G v = 0 := by
      simp [layer,start v root]
    have none : ¬(earlier a z F G v).Nonempty := by
      rintro ⟨y,hy⟩
      have lt := (mem_filter.mp hy).2.2.2
      rw [lowest] at lt
      exact (Nat.not_lt_zero _) lt
    rw [parent,ite_eq_left (start v root m),prefer,dite_eq_right none]
  intro v hv off
  have h := predecessor a z F G v off hv
  have mem : parent a z F G v ∈ earlier a z F G v := by
    rw [parent,ite_eq_left (show v ∈ ball a z F G m from hv),prefer,dite_eq_left h]
    exact min'_mem _ h
  obtain ⟨reached,adj,lt⟩ := (mem_filter.mp mem).2
  exact ⟨reached,lt,adj⟩

end GroupOptimization.GeneralDeltaIP.ForestCode
