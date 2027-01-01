import GeneralDeltaChallenges.AstraWalksEmptyLeaf
import GeneralDeltaIP.AstraWalks.Consume

/-! # Counting basic observations, sharing the branch balls with the later cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {k : ℕ}

namespace Portions

variable {P : Family n k C} {A : Config n k} {s : Fin k → ℚ}
    {i j l : Fin k} {v x y : Fin n} {t q : ℕ}
variable {basic : Mask n → Prop} {later : Mask n}

theorem ban_form {Y : Mask n} (h : ValidBan P Y) : Form (IsBall P) k Y := by
  rcases h with rfl|⟨B,c,p,g⟩
  · exact ⟨∅,by simp,by simp,by simp [Depends]⟩
  refine ⟨B,c,fun b m ↦ ?_,fun x y t ↦ ?_⟩
  · obtain ⟨v,r,z,u,l,e⟩ := p b m
    exact ⟨v,r,z,by linarith,by linarith,.inl e⟩
  rw [g,g]
  exact forall_congr' fun b ↦ forall_congr' fun m ↦ t b m

theorem complexity_le (P : Family n k C) :
    2*height C + k*(k+2) ≤ complexity C ∧ 3*k ≤ complexity C := by
  have m : 1 ≤ fragments C := P.pos.trans (Nat.le_add_right ..)
  unfold complexity
  have l := P.count.le
  have t := Nat.mul_le_mul l (Nat.add_le_add_right l 2)
  constructor <;> nlinarith

theorem split_form {Y : Finset (Mask n)} {X : Mask n} (B : Fin k → Mask n)
    (D : Fin k → Mask n) (U : Fin k → Finset (Mask n))
    (b : ∀ i, IsBall P (B i)) (d : ∀ i, IsBall P (D i))
    (u : ∀ i, ∀ v ∈ U i, IsBall P v)
    (h : Inputs P basic later) (g : ∀ v ∈ Y, basic v)
    (len : Y.card + k*(k+2) ≤ complexity C) (c : ∀ i, (U i).card ≤ k)
    (p : ∀ x y, (∀ v ∈ Y, x ∈ v ↔ y ∈ v) → (∀ i, x ∈ B i ↔ y ∈ B i) →
      (∀ i, x ∈ D i ↔ y ∈ D i) → (∀ i, ∀ v ∈ U i, x ∈ v ↔ y ∈ v) →
      (x ∈ X ↔ y ∈ X)) : Form basic (complexity C) X := by
  let E i := insert (B i) (insert (D i) (U i))
  refine ⟨Y ∪ univ.biUnion E,(card_union_le ..).trans ?_,?_,?_⟩
  · apply le_trans _ len
    apply Nat.add_le_add_left
    simpa using card_biUnion_le_card_mul univ E (k+2) (fun i _ ↦
      (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ (c i)))))
  · intro v m
    rcases mem_union.mp m with t|t
    · exact g v t
    obtain ⟨i,_,t⟩ := mem_biUnion.mp t
    apply h.includes
    rcases mem_insert.mp t with rfl|t
    · exact b i
    rcases mem_insert.mp t with rfl|t
    · exact d i
    exact u i _ t
  intro x y a
  have q i v (m : v ∈ E i) := a v (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,m⟩))
  exact p x y (fun _ m ↦ a _ (mem_union_left _ m)) (fun i ↦ q i _ (mem_insert_self ..))
    (fun i ↦ q i _ (mem_insert_of_mem (mem_insert_self ..)))
    (fun i _ m ↦ q i _ (mem_insert_of_mem (mem_insert_of_mem m)))

theorem config_form (h : Inputs P basic later) (g : Invariant P A) :
    Form basic (complexity C) (remaining P A ∪ later) := by
  obtain ⟨Y,c,b,t,l⟩ := h.branch
  choose U len v dep using fun i ↦ ban_form (g.bans i)
  refine split_form (Y := Y) (fun i ↦ front P (head P A i) (A.budget i))
    (fun i ↦ back P (head P A i) (a C)) U ?_ ?_ v h b
    ((Nat.add_le_add_right c _).trans (complexity_le P).1) len ?_
  · intro i
    obtain ⟨u,w,z⟩ := g.budgets i
    exact ⟨_,_,z,u,by linarith [P.small.2],.inr rfl⟩
  · intro i
    exact ⟨_,_,P.grid_a,P.small.1.le,by linarith [P.small.2],.inl rfl⟩
  intro x y a f d m
  simp only [mem_union,remaining,mem_filter]
  refine or_congr (and_congr (t x y a) (and_congr ?_ ?_)) (l x y a)
  · exact exists_congr fun i ↦ and_congr_right fun _ ↦ f i
  exact forall_congr' fun i ↦ imp_congr (dep i _ _ (m i)) (not_congr (d i))

theorem stencil_form (h : Inputs P basic later) (p : Choice P A s j) :
    Form basic (complexity C) (stencil P A s j) := by
  obtain ⟨B,c,g,u⟩ := ban_form (region_valid p)
  let F i := front P (head P A i) (a C)
  let D i := back P (newHead P A s j i) (a C)
  refine ⟨B ∪ univ.image F ∪ univ.image D,?_,?_,?_⟩
  · have e : (univ.image F).card ≤ k := card_image_le.trans (by simp)
    have d : (univ.image D).card ≤ k := card_image_le.trans (by simp)
    refine (card_union_le ..).trans ((Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add c e)) d).trans ?_)
    linarith [(complexity_le P).2]
  · intro b m
    apply h.includes
    have lt : a C < 1 := by linarith [P.small.2]
    rcases mem_union.mp m with z|z
    · rcases mem_union.mp z with q|q
      · exact g _ q
      obtain ⟨i,_,rfl⟩ := mem_image.mp q
      exact ⟨_,_,P.grid_a,P.small.1.le,lt,.inr rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp z
    exact ⟨_,_,P.grid_a,P.small.1.le,lt,.inl rfl⟩
  intro x y a
  simp only [stencil,mem_filter]
  refine and_congr (u x y (fun _ m ↦ a _ (mem_union_left _ (mem_union_left _ m))))
    (and_congr ?_ ?_)
  · exact exists_congr fun i ↦ and_congr_right fun _ ↦ a (F i)
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
  exact exists_congr fun i ↦ and_congr_right fun _ ↦ a (D i)
    (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
