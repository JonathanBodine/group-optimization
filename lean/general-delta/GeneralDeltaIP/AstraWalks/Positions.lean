import GeneralDeltaIP.AstraWalks.Maximal

/-! # Numbering the positions of a closed trail -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {x y : State V} {S : Finset I}

private def push {A : Type} (a : A) (p : ℕ → A) : ℕ → A
  | 0 => a
  | n+1 => p n

private theorem label [Nonempty I] (p : Segment f S x y) :
    ∃ (t : ℕ → State V) (e : ℕ → I), t 0 = x ∧ t S.card = y ∧
    (range S.card).image e = S ∧ ∀ i < S.card, (f (e i)).Goes (t i) (t (i+1)) := by
  induction p with
  | empty => exact ⟨fun _ ↦ _,fun _ ↦ Classical.arbitrary I,rfl,rfl,by simp,by simp⟩
  | @cons X x y z j h fresh p ih =>
    obtain ⟨t,e,start,last,full,go⟩ := ih
    rw [card_insert_of_notMem fresh]
    refine ⟨push x t,push j e,rfl,last,?_,?_⟩
    · ext i
      constructor
      · intro hi
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
        cases k with
        | zero => exact mem_insert_self _ _
        | succ k =>
          refine mem_insert_of_mem ?_
          rw [← full]
          exact mem_image.mpr ⟨k,by simpa using hk,rfl⟩
      intro hi
      rcases mem_insert.mp hi with rfl|hi
      · exact mem_image.mpr ⟨0,by simp,rfl⟩
      rw [← full] at hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨k+1,by simpa using hk,rfl⟩
    rintro (_|k) hk
    · simpa [push,start] using h
    exact go k (Nat.lt_of_succ_lt_succ hk)

theorem tour (h : Connected f S) (w : Word f S) : Nonempty (Tour f S) := by
  obtain ⟨x,p⟩ := longest h w
  have : Nonempty I := ⟨w.1.choose⟩
  obtain ⟨t,e,i,j,m,g⟩ := label p
  have inj : Set.InjOn e (range S.card) := card_image_iff.mp (by rw [m,card_range])
  exact ⟨⟨t,e,fun _ a _ b ↦ inj (mem_range.mpr a) (mem_range.mpr b),m,g,j.trans i.symm⟩⟩

namespace Tour

variable (T : Tour f S)

def slab (i j : ℕ) := (Ico i j).image T.edge

theorem subset {i j : ℕ} (hj : j ≤ S.card) : T.slab i j ⊆ S := by
  intro e he
  obtain ⟨k,hk,rfl⟩ := mem_image.mp he
  apply T.covers.subset
  exact mem_image.mpr ⟨k,mem_range.mpr ((mem_Ico.mp hk).2.trans_le hj),rfl⟩

theorem telescope {i j : ℕ} (hi : i ≤ j) (hj : j ≤ S.card) :
    ∑ e ∈ T.slab i j, (f e).val = atom (T.x i) - atom (T.x j) := by
  have sub : ↑(Ico i j) ⊆ Set.Iio S.card := fun _ h ↦ (mem_Ico.mp h).2.trans_le hj
  unfold slab
  rw [sum_image (T.inj.mono sub)]
  refine (sum_congr rfl (fun k hk ↦ value (T.arc k (sub hk)))).trans ?_
  simpa only [neg_sub_neg] using sum_Ico_sub (fun k ↦ -atom (T.x k)) hi

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
