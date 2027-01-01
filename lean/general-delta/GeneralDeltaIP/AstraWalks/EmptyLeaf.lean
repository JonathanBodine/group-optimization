import GeneralDeltaIP.AstraWalks.CellForms

/-! # Emptying a leaf, with a uniform crossing bound throughout each chain -/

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

theorem begin_inv (P : Family n k C) : Invariant P (initial C) := by
  refine ⟨by simp [initial],fun _ ↦ ⟨P.small.1.le,le_rfl,P.grid_a⟩,
    fun i _ ↦ (P.short i).le,fun _ ↦ Or.inl rfl,fun i t p ↦ ?_⟩
  refine iff_of_true (in_remaining.mpr ⟨P.mem i t p,⟨i,?_,?_⟩,?_⟩) (Nat.zero_le _)
  · exact Nat.zero_le _
  · rw [current_head (show active P (initial C) i from Nat.zero_le _)]
    exact near_later p (Nat.zero_le _)
  simp [initial]

theorem few_of_suffix {S : Mask n} (p : Fin k → ℕ)
    (h : ∀ i t, t ≤ P.last i → (P.x i t ∈ S ↔ p i ≤ t)) : Few P S := by
  have b (i : Fin k) (t) (a : t ∈ cross P S i) : p i = t+1 := by
    obtain ⟨m,c⟩ := mem_filter.mp a
    have l := mem_range.mp m
    rw [h _ _ l.le,h _ _ l] at c
    omega
  have le (i) (_ : i ∈ univ) : (cross P S i).card ≤ 1 := by
    exact card_le_one.mpr fun x p y q ↦ Nat.succ.inj ((b i x p).symm.trans (b i y q))
  have z : ∑ i, (cross P S i).card ≤ k := by simpa using sum_le_sum le
  intro heavy m
  have := P.count
  omega

theorem few_now (h : Inputs P basic later) (g : Invariant P A) :
    Few P (remaining P A ∪ later) := by
  apply few_of_suffix A.cur
  intro i t p
  rw [mem_union,or_iff_left (disjoint_left.mp h.apart (P.mem i t p)),g.suffix i t p]

theorem few_during (h : Inputs P basic later) (g : Invariant P A)
    (p : Choice P A s j) (V : Mask n)
    (l : remaining P (update P A s j) ∪ later ⊆ V)
    (u : V ⊆ (remaining P A ∪ later) \ piece P A s j) : Few P V := by
  apply few_of_suffix (update P A s j).cur
  intro i t e
  rw [← (preserved g p).suffix i t e]
  refine ⟨fun m ↦ ?_,fun m ↦ l (mem_union_left _ m)⟩
  obtain ⟨a,b⟩ := mem_sdiff.mp (u m)
  have prev := (mem_union.mp a).resolve_right (disjoint_left.mp h.apart (P.mem i t e))
  exact (oneStep P A s j g p).2.2.1 _ ⟨i,t,e,rfl⟩ prev (fun c ↦ b (take_all g p c))

theorem piece_eq (h : Inputs P basic later) (g : Invariant P A) (p : Choice P A s j) :
    ((remaining P A ∪ later) \ (remaining P (update P A s j) ∪ later)) ∩ stencil P A s j =
      piece P A s j := by
  rw [(oneStep P A s j g p).1.2.2]
  ext v
  have l : v ∈ remaining P A → v ∉ later := fun m ↦ disjoint_left.mp h.apart (mem_filter.mp m).1
  simp only [mem_inter,mem_sdiff,mem_union]
  tauto

theorem drops (g : Invariant P A) (p : Choice P A s j) :
    remaining P (update P A s j) ⊂ remaining P A :=
  ⟨shrinks g p,fun m ↦
    let v := mem_sdiff.mp (emitted _ (take_all g p (principal p)))
    v.2 (m v.1)⟩

theorem progress (h : Inputs P basic later) (g : Invariant P A) (p : Choice P A s j) :
    Segment P basic (remaining P A ∪ later) (remaining P (update P A s j) ∪ later)
        (stencil P A s j) (head P A j) := by
  refine ⟨⟨union_subset_union (shrinks g p) Subset.rfl,?_⟩,config_form h g,
    config_form h (preserved g p),stencil_form h p,?_⟩
  · intro u
    obtain ⟨m,z⟩ := mem_sdiff.mp (emitted _ (take_all g p (principal p)))
    exact (mem_union.mp (u (mem_union_left _ m))).elim z
      (disjoint_left.mp h.apart (mem_filter.mp m).1)
  dsimp only
  rw [piece_eq h g p]
  exact ⟨fun _ m ↦ (centered p m).symm,few_now h g,few_during h g p⟩

theorem choose_head (m : (remaining P A).Nonempty) : ∃ s j, Choice P A s j := by
  obtain ⟨x,m⟩ := m
  obtain ⟨i,a,_⟩ := (in_remaining.mp m).2.1
  obtain ⟨s,g⟩ := goodBalls P A
  let E := univ.filter (active P A)
  obtain ⟨j,h,r⟩ := E.exists_max_image (fun i ↦ (profile P A s i).card)
    ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  refine ⟨s,j,fun i _ ↦ g i,(mem_filter.mp h).2,fun l p sub ↦ ?_⟩
  exact (eq_of_subset_of_card_le sub (r l (mem_filter.mpr ⟨mem_univ _,p⟩))).symm.subset

theorem all_steps (h : Inputs P basic later) (g : Invariant P A) (f : ℕ)
    (l : (remaining P A).card ≤ f) : Sweep P basic later A f := by
  induction f generalizing A with
  | zero => exact .done (card_eq_zero.mp (Nat.eq_zero_of_le_zero l))
  | succ f ih =>
    rcases (remaining P A).eq_empty_or_nonempty with z|z
    · exact .done z
    refine .step (choose_head z) (fun _ _ ↦ progress h g) fun _ _ p ↦
      ih (preserved g p) ?_
    exact Nat.le_of_lt_succ ((card_lt_card (drops g p)).trans_le l)

theorem emptyLeaf : EmptyLeaf := by
  intro n k C P basic later h
  obtain ⟨B,c,b,t,l⟩ := h.branch
  have m : B.card ≤ complexity C := c.trans (Nat.le_add_right ..)
  have f : Form basic (complexity C) (P.T ∪ later) :=
    ⟨B,m,b,fun x y a ↦ by simp only [mem_union,t x y a,l x y a]⟩
  have g := begin_inv P
  refine ⟨f,⟨B,m,b,l⟩,?_,all_steps h g _ ?_⟩
  · have sub : remaining P (initial C) ∪ later ⊆ P.T ∪ later :=
      union_subset_union (filter_subset ..) Subset.rfl
    rcases eq_or_ssubset_of_subset sub with e|e
    · exact .inl e
    refine Or.inr ⟨⟨0,P.size⟩,e,f,config_form h g,⟨∅,by simp,by simp,by simp [Depends]⟩,?_⟩
    have aux (V : Mask n) (s : remaining P (initial C) ∪ later ⊆ V) : Few P V := by
      apply few_of_suffix (fun _ ↦ 0)
      intro i t a
      exact iff_of_true (s (mem_union_left _ ((g.suffix i t a).mpr (Nat.zero_le _)))) (Nat.zero_le _)
    exact ⟨by simp,aux _ sub,fun V s _ ↦ aux V s⟩
  · have t : 1 ≤ 4*fragments C := Nat.one_le_iff_ne_zero.mpr (by have := P.count; omega)
    exact (card_le_univ _).trans (by rw [Fintype.card_fin]; exact Nat.le_mul_of_pos_left _ t)

end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
