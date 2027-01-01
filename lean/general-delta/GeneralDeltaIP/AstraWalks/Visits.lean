import GeneralDeltaIP.AstraWalks.Positions

/-! # Cutting a cyclic trail at all visits to one state -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {S : Finset I}

namespace Tour

variable (T : Tour f S)

private theorem build (R : Finset ℕ) (x : State V) (ok : ∀ i ∈ R, i < S.card ∧ T.x i = x)
    (X : Finset I) (zero : ∑ e ∈ X, (f e).val = 0)
    (inc : ∀ i ∈ R, ∀ k, i ≤ k → k < S.card → T.edge k ∈ X) :
    ∃ p : ℕ → Finset I, (∀ i ∈ R, Word f (p i) ∧ p i ⊆ X) ∧
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (p i) (p j) := by
  induction R using Finset.strongInductionOn generalizing X with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ ↦ ∅,by simp⟩
    let i := R.min' ne
    have hi : i ∈ R := min'_mem _ _
    have least : ∀ j ∈ R, i ≤ j := fun j h ↦ min'_le _ _ h
    rcases (R.erase i).eq_empty_or_nonempty with h|h
    · have eq : ∀ j ∈ R, j = i := by
        intro j hj
        by_contra bad
        have u := mem_erase.mpr ⟨bad,hj⟩
        rw [h] at u
        exact notMem_empty _ u
      exact ⟨fun _ ↦ X,fun _ _ ↦ ⟨⟨⟨_,inc i hi i le_rfl (ok i hi).1⟩,zero⟩,Subset.rfl⟩,
        fun j hj k hk diff ↦ (diff ((eq _ hj).trans (eq _ hk).symm)).elim⟩
    let j := (R.erase i).min' h
    obtain ⟨diff,hj⟩ := mem_erase.mp (show j ∈ R.erase i from min'_mem _ _)
    have lt := (least j hj).lt_of_ne diff.symm
    let W := T.slab i j
    have inside : W ⊆ X := by
      intro z hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      exact inc i hi _ (mem_Ico.mp hk).1 ((mem_Ico.mp hk).2.trans (ok j hj).1)
    have wz : Word f W := by
      refine ⟨⟨T.edge i,mem_image.mpr ⟨i,mem_Ico.mpr ⟨le_rfl,lt⟩,rfl⟩⟩,?_⟩
      unfold W
      rw [T.telescope lt.le (ok j hj).1.le,
        (ok i hi).2,(ok j hj).2,sub_self]
    have rest : ∑ e ∈ X \ W, (f e).val = 0 := by
      simpa [wz.2,zero] using sum_sdiff (f := fun e ↦ (f e).val) inside
    have keep : ∀ l ∈ R.erase i, ∀ k, l ≤ k → k < S.card → T.edge k ∈ X \ W := by
      intro l hl k lk kt
      refine mem_sdiff.mpr ⟨inc l (mem_erase.mp hl).2 k lk kt,?_⟩
      intro bad
      obtain ⟨m,hm,eq⟩ := mem_image.mp bad
      have mj := (mem_Ico.mp hm).2
      have mk := T.inj (mj.trans (ok j hj).1) kt eq
      exact mj.not_ge (((show j ≤ l from min'_le _ _ hl).trans lk).trans mk.ge)
    obtain ⟨p,hp,d⟩ := ih _ (erase_ssubset hi) (fun _ h ↦ ok _ (mem_erase.mp h).2) _ rest keep
    have mem := fun (k : ℕ) (hk : k ∈ R) (e : k ≠ i) ↦ mem_erase.mpr ⟨e,hk⟩
    have sep (k) (hk : k ∈ R.erase i) : Disjoint W (p k) :=
      disjoint_left.mpr fun _ w t ↦ (mem_sdiff.mp ((hp _ hk).2 t)).2 w
    refine ⟨fun k ↦ if k = i then W else p k,?_,?_⟩
    · intro k hk
      dsimp only
      split
      · exact ⟨wz,inside⟩
      next e =>
        obtain ⟨u,t⟩ := hp k (mem _ hk e)
        exact ⟨u,t.trans sdiff_subset⟩
    intro k hk l hl n
    dsimp only
    split <;> split
    · grind
    · exact sep l (mem _ hl (by assumption))
    · exact (sep k (mem _ hk (by assumption))).symm
    exact d k (mem _ hk (by assumption)) l (mem _ hl (by assumption)) n

theorem count (w : FewWords f a) (h : Word f S) (x : State V) :
    ((range S.card).filter fun i ↦ T.x i = x).card ≤ a := by
  let R := (range S.card).filter fun i ↦ T.x i = x
  obtain ⟨p,hp,d⟩ := T.build R x (by simp [R]) S h.2 (fun _ _ k _ hk ↦ by
    apply T.covers.subset
    exact mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩)
  simpa using w (fun i : R ↦ p i.1) (fun i ↦ (hp _ i.2).1)
    (fun i j ne ↦ d _ i.2 _ j.2 (mt Subtype.ext ne))

theorem loads (w : FewWords f a) (h : Word f S) (v : V) :
    ((range S.card).filter fun i ↦ (T.x i).1 = v).card ≤ 2*a ∧
    (S.filter fun i ↦ (f i).tail.1 = v ∨ (f i).head.1 = v).card ≤ 4*a := by
  let R := (range S.card).filter fun i ↦ (T.x i).1 = v
  let A (b : Bool) := (range S.card).filter fun i ↦ T.x i = (v,b)
  have small : R.card ≤ 2*a := by
    have sub : R ⊆ A false ∪ A true := by
      intro i hi
      obtain ⟨u,t⟩ := mem_filter.mp hi
      cases eq : (T.x i).2
      · exact mem_union_left _ (mem_filter.mpr ⟨u,Prod.ext t eq⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨u,Prod.ext t eq⟩)
    rw [two_mul]
    exact (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add (T.count w h _) (T.count w h _)))
  let before (i : ℕ) := T.edge (if i = 0 then S.card-1 else i-1)
  refine ⟨small, le_trans (card_le_card (t := R.image T.edge ∪ R.image before) ?_) ?_⟩
  · intro e he
    obtain ⟨m,r⟩ := mem_filter.mp he
    rw [← T.covers] at m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    have lt := mem_range.mp hi
    have u : (T.x i).1 = v ∨ (T.x (i+1)).1 = v := by
      rcases tips (T.arc i lt) with ⟨l,t⟩|⟨l,t⟩ <;> grind
    rcases u with left|right
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,left⟩,rfl⟩)
    apply mem_union_right
    apply mem_image.mpr
    by_cases last : i+1 = S.card
    · rw [last,T.closed] at right
      exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),right⟩,by simp [before,← last]⟩
    exact ⟨i+1,mem_filter.mpr ⟨mem_range.mpr (by omega),right⟩,by simp [before]⟩
  exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))

end Tour

theorem euler : Euler := by
  intro V I f a S w c h
  obtain ⟨T⟩ := tour c h
  exact ⟨T,T.loads w h⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
