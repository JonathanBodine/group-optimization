import GeneralDeltaIP.AstraWalks.MinCut

/-! # Adding one tail to the target at every branch -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Network
open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E]
variable {D : Net V E} {S T R F : Finset V} {O U Z : Finset E} {k b n : ℕ}
  {u v : V} {e : E}

omit [Fintype V] in
private theorem escape (side : Side D T R) (h : minimal D T Z) (m : e ∈ Z)
    (stop : D.head e ∈ R) :
    ∃ a ∈ boundary D R, ¬ Access D Z (D.tail a) := by
  by_contra! no
  have stays (x) (l : Access D (Z.erase e) x) : x ∈ R ∨ Access D Z x := by
    induction l with
    | start => exact .inl side.1
    | @step a _ v ih =>
      by_cases u : D.head a ∈ R
      · exact .inl u
      have ne : a ≠ e := by rintro rfl; exact u stop
      have free : a ∉ Z := fun w ↦ v (mem_erase.mpr ⟨ne,w⟩)
      exact .inr (.step (ih.elim (fun w ↦ no _ (exit_iff.mpr ⟨w,u⟩)) id) free)
  exact h.2 e m ⟨(erase_subset ..).trans h.1.1,fun x t a ↦ (stays x a).elim
    (fun r ↦ disjoint_left.mp side.2.1 r t) (h.1.2 _ t)⟩

omit [Fintype V] [Fintype E] in
private theorem enlarge (h : minimal D T Z) (n : ¬ Access D Z u) : minimal D (insert u T) Z := by
  refine ⟨⟨h.1.1,?_⟩,fun e m c ↦ h.2 e m ⟨c.1,fun _ v ↦ c.2 _ (mem_insert_of_mem v)⟩⟩
  intro x t
  rcases mem_insert.mp t with rfl|t
  · exact n
  exact h.1.2 x t

private theorem charge_succ (b n : ℕ) : charge b (n+1) = b + b*charge b n := by
  unfold charge
  rw [sum_range_succ',mul_sum]
  rw [add_comm]
  simp [pow_succ']

private def Blocks (D : Net V E) (T : Finset V) (b : ℕ) (O : Finset E) :=
  ∀ Z, minimal D T Z → Z.card ≤ b → ∀ e ∈ Z, e ∈ O ∨ ¬ Access D O (D.tail e)

private theorem solve (D : Net V E) (T : Finset V) (b n k : ℕ) (h : Lower D T k) (slack : b < k+n) :
    ∃ O ⊆ D.unit, O.card ≤ charge b n ∧ Blocks D T b O := by
  induction n generalizing k T with
  | zero =>
    refine ⟨∅,empty_subset _,Nat.zero_le _,?_⟩
    intro Z c z
    have d := (h _ (source c.1)).trans (card_le_card closed)
    omega
  | succ n ih =>
    by_cases big : b < k
    · refine ⟨∅,empty_subset _,Nat.zero_le _,?_⟩
      intro Z c z
      exact (big.not_ge ((h _ (source c.1)).trans ((card_le_card closed).trans z))).elim
    by_cases w : ∃ R, Side D T R ∧ (boundary D R).card = k
    · obtain ⟨R,s,m,l⟩ := least h w
      have more (e) (u : e ∈ boundary D R) : Lower D (insert (D.tail e) T) (k+1) := by
        intro F a
        obtain ⟨v,d⟩ := disjoint_insert_right.mp a.2.1
        have p : Side D T F := ⟨a.1,d,a.2.2⟩
        exact lt_of_le_of_ne (h F p) fun eq ↦ v (l F p eq.symm (exit_iff.mp u).1)
      choose! O unit size good using fun e u ↦ ih _ _ (more e u) (by omega)
      let A := boundary D R
      let B := A ∪ A.biUnion O
      have le : A.card ≤ b := m.le.trans (le_of_not_gt big)
      refine ⟨B,union_subset s.2.2 (biUnion_subset.mpr unit),?_,?_⟩
      · rw [charge_succ]
        exact (card_union_le ..).trans (Nat.add_le_add le
          ((card_biUnion_le_card_mul A O _ size).trans (Nat.mul_le_mul_right _ le)))
      intro Z c z e u
      by_cases v : e ∈ B
      · exact .inl v
      right
      intro a
      have r := inside s.1 (show A ⊆ B from subset_union_left) a
      have t : D.head e ∈ R := Classical.byContradiction fun t ↦
        v (mem_union_left _ (exit_iff.mpr ⟨r,t⟩))
      obtain ⟨j,q,y⟩ := escape s c u t
      have sub : O j ⊆ B := (subset_biUnion_of_mem O q).trans subset_union_right
      exact (good j q Z (enlarge c y) z e u).elim (fun w ↦ v (sub w))
        (fun no ↦ no (a.shrink sub))
    have more : Lower D T (k+1) := fun F a ↦ lt_of_le_of_ne (h _ a)
      (fun eq ↦ w ⟨F,a,eq.symm⟩)
    obtain ⟨O,m,s,t⟩ := ih _ _ more (by omega)
    exact ⟨O,m,s.trans (by unfold charge; rw [sum_range_succ]; omega),t⟩

theorem blocking : Blocking := fun D T b k h ↦ solve D T b (b+1-k) k h (by omega)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Network
