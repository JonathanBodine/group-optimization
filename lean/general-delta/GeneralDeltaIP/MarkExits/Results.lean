import GeneralDeltaIP.MarkExits.Discard

/-! # Distinct exits survive in every small sample

Adding a piece can add only its exits to the boundary. The protected
lower bound forces equality at each step, so no old boundary vertex
disappears and none of the new exits is shared.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset GraphReduction
open scoped Classical

namespace ExitSelection

variable {ι C V : Type} {G : Ends ι V} {e : C → Fin 3 → ι} {s d : ℕ}
    {Y : Set ι} {L : C → Set ι} {F A : Finset C} {c : C}

theorem border_insert (G : Ends ι V) (Y : Set ι) (L : C → Set ι) (A : Finset C) (c : C) :
    border G (sample Y L (insert c A)) ⊆ border G (sample Y L A) ∪ exits G Y (L c) := by
  rw [sample_insert]
  rintro v ⟨hit,i,out,inc⟩
  have back : v ∈ touches G (sample Y L A)ᶜ := ⟨i,fun h ↦ out (.inl h),inc⟩
  by_cases old : v ∈ touches G (sample Y L A)
  · exact .inl ⟨old,back⟩
  rw [touches_union] at hit
  refine .inr ⟨⟨?_,i,?_,inc⟩,?_⟩
  · rw [touches_union]
    exact .inr (hit.resolve_left old)
  · exact fun h ↦ out (Set.union_subset_union (subset_sample Y L A) Set.Subset.rfl h)
  rintro ⟨⟨j,hj,touch⟩,_⟩
  exact old ⟨j,subset_sample Y L A hj,touch⟩

variable [Fintype V]

theorem sample_upper (count : ∀ c ∈ A, (exits G Y (L c)).ncard = d) :
    width G (sample Y L A) ≤ width G Y + d * A.card := by
  induction A using Finset.induction_on with
  | empty => simp [sample]
  | @insert c A hc ih =>
    have step := (Set.ncard_le_ncard (border_insert G Y L A c)).trans (Set.ncard_union_le _ _)
    rw [count c (mem_insert_self ..)] at step
    have prev := ih fun b hb ↦ count b (mem_insert_of_mem hb)
    rw [card_insert_of_notMem hc,Nat.mul_succ]
    unfold width at prev ⊢
    omega

variable [Fintype C]

theorem sample_step (pool : Pool G e s d Y F L) (large : 2 * (allowance s + s) ≤ Fintype.card C)
    (sub : insert c A ⊆ F) (size : (insert c A).card ≤ s) (fresh : c ∉ A)
    (count : ∀ b ∈ insert c A, (exits G Y (L b)).ncard = d) :
    border G (sample Y L (insert c A)) = border G (sample Y L A) ∪ exits G Y (L c) ∧
      Disjoint (border G (sample Y L A)) (exits G Y (L c)) := by
  have lo := sample_lower pool large sub size
  rw [card_insert_of_notMem fresh,Nat.mul_succ] at lo
  have hi := sample_upper (A := A) fun b hb ↦ count b (mem_insert_of_mem hb)
  have bound := border_insert G Y L A c
  have union := Set.ncard_le_ncard bound
  have eq := Set.ncard_union_add_ncard_inter (border G (sample Y L A)) (exits G Y (L c))
  rw [count c (mem_insert_self ..)] at eq
  unfold width at lo hi
  exact ⟨Set.eq_of_subset_of_ncard_le bound (by omega),
    Set.disjoint_iff_inter_eq_empty.mpr ((Set.ncard_eq_zero).mp (by omega))⟩

end ExitSelection

open ExitSelection

theorem selectExits : SelectExits := by
  intro ι C V _ _ _ G e s d Y F L hs large pool
  obtain ⟨T,sub,many,count⟩ := discard pool
  refine ⟨T,sub,many,count,fun c _ ↦ contact G Y (L c),?_,?_⟩
  · intro c hc b hb ne v hit
    by_contra off
    have sep := pool.separate c (sub hc) b (sub hb) ne
    have xc := shared (pool.pieces b (sub hb)).2.2.1 sep hit.1 hit.2 off
    have xb := shared (pool.pieces c (sub hc)).2.2.1 sep.symm hit.2 hit.1 off
    have ct : insert c ({b} : Finset C) ⊆ T := insert_subset hc (singleton_subset_iff.mpr hb)
    have size : (insert c ({b} : Finset C)).card ≤ s := by simp [ne]; omega
    have dis := (sample_step pool large (ct.trans sub) size (by simp [ne])
      (fun _ h ↦ count _ (ct h))).2
    exact Set.disjoint_left.mp dis (by simpa [sample] using xb.1) xc
  intro A ha size c hc
  have removed : insert c (A.erase c) = A := insert_erase hc
  have ct : insert c (A.erase c) ⊆ T := by rw [removed]; exact ha
  have eq := (sample_step pool large (ct.trans sub) (by rw [removed]; exact size)
    (notMem_erase _ _) (fun _ h ↦ count _ (ct h))).1
  rw [removed] at eq
  rw [eq]
  exact Set.subset_union_right

end GroupOptimization.GeneralDeltaIP.Mark
