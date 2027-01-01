import GeneralDeltaIP.Paper3.CliqueMap

/-!
# Metric and rank estimates for small Hamming balls
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

variable {E M T : Type} [Fintype M]


omit [Fintype M] in
@[simp] theorem twice (x : Bits M) : x + x = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

omit [Fintype M] in
theorem support_add (x y : Bits M) :
    support (x + y) = (support x \ support y) ∪ (support y \ support x) := by
  ext i
  simp only [mem_support, Pi.add_apply, Set.mem_union, Set.mem_sdiff]
  exact (by decide : ∀ a b : ZMod 2, a + b ≠ 0 ↔
    (a ≠ 0 ∧ ¬b ≠ 0) ∨ (b ≠ 0 ∧ ¬a ≠ 0)) _ _

theorem weight_add (x y : Bits M) :
    wt (x + y) = (support x \ support y).ncard + (support y \ support x).ncard := by
  unfold wt
  rw [support_add, Set.ncard_union_eq]
  exact Set.disjoint_left.mpr fun _ h h' ↦ h.2 h'.1

theorem weight_triangle (x y : Bits M) : wt (x + y) ≤ wt x + wt y := by
  rw [weight_add]
  exact Nat.add_le_add (Set.ncard_le_ncard Set.sdiff_subset)
    (Set.ncard_le_ncard Set.sdiff_subset)

theorem through (x y z : Bits M) : wt (x + y) ≤ wt (x + z) + wt (y + z) := by
  simpa only [add_add_add_comm x z y z, twice, add_zero] using
    weight_triangle (x + z) (y + z)

def Covered (A : Mat M E) (P : E → Prop) (d : ℕ) :=
  ∃ W : Space M, finrank (ZMod 2) W ≤ d ∧ ∀ e, P e →
    ∃ w ∈ W, wt (A.col e + w) ≤ 2

omit [Fintype M] in
theorem Covered.mono {A : Mat M E} {P Q : E → Prop} {d n : ℕ}
    (h : Covered A P d) (hP : ∀ e, Q e → P e) (hnd : d ≤ n) : Covered A Q n := by
  obtain ⟨W,hr,hw⟩ := h
  exact ⟨W,hr.trans hnd,fun e he ↦ hw e (hP e he)⟩

theorem Covered.union {A : Mat M E} {P Q : E → Prop} {d n : ℕ}
    (hP : Covered A P d) (hQ : Covered A Q n) :
    Covered A (fun e ↦ P e ∨ Q e) (d + n) := by
  obtain ⟨W,hr,hw⟩ := hP
  obtain ⟨Y,hs,hy⟩ := hQ
  refine ⟨W ⊔ Y, ?_, ?_⟩
  · have := Submodule.finrank_sup_add_finrank_inf_eq W Y
    omega
  intro e he
  rcases he with hp|hq
  · obtain ⟨w,h,le⟩ := hw e hp
    exact ⟨w,Submodule.mem_sup_left h,le⟩
  obtain ⟨w,h,le⟩ := hy e hq
  exact ⟨w,Submodule.mem_sup_right h,le⟩

theorem union_many {A : Mat M E} {P : T → E → Prop} {d : ℕ} (I : Finset T)
    (h : ∀ i ∈ I, Covered A (P i) d) :
    Covered A (fun e ↦ ∃ i ∈ I, P i e) (I.card * d) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨⊥,by simp,fun _ h' ↦ by simp at h'⟩
  | @insert i I hi ih =>
    have hi' := h i (Finset.mem_insert_self _ _)
    have last := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    apply (last.union hi').mono
    · rintro e ⟨j,hj,he⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr he
      exact Or.inl ⟨j,hj,he⟩
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]

theorem cover_sparse [DecidableEq M] {A : Mat M E} {P : E → Prop} (b : Bits M)
    (S : Set M) (h : ∀ e, P e → (support (A.col e + b) \ S).ncard ≤ 2) :
    Covered A P (S.ncard + 1) := by
  let D := insert b ((fun i : M ↦ Pi.single i (1 : ZMod 2)) '' S)
  let W := Submodule.span (ZMod 2) D
  refine ⟨W,(finrank_span_le_ncard D (Set.toFinite _)).trans
    ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right Set.ncard_image_le _)),?_⟩
  intro e he
  let x := A.col e + b
  let y := S.indicator x
  have hw : y ∈ W := by
    rw [← basis_sum y]
    apply W.sum_mem
    intro i _
    by_cases hi : i ∈ S
    · exact W.smul_mem _ (Submodule.subset_span
        (Set.mem_insert_of_mem b (Set.mem_image_of_mem _ hi)))
    simp [y,hi]
  have hb : b ∈ W := Submodule.subset_span (Set.mem_insert b _)
  refine ⟨b+y,W.add_mem hb hw,?_⟩
  rw [← add_assoc]
  change wt (x+y) ≤ 2
  apply le_trans _ (h e he)
  refine Set.ncard_le_ncard ?_
  intro i hi
  by_cases hs : i ∈ S
  · simp [y,hs,CharTwo.add_self_eq_zero] at hi
  exact ⟨show x i ≠ 0 from by simpa [y,hs] using hi,hs⟩

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
