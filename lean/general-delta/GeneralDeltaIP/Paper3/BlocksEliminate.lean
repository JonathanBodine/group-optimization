import GeneralDeltaIP.Paper3.BlocksPivot

/-!
# Elimination runs that never pivot in a previously conflicting block
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Function TableCluster
open Module (finrank)
open scoped Classical

namespace Test

open Flow.Equality Matrix

variable {K I E : Type} [Field K] {M : Matrix I E K}
  {R R' : Set I} {C C' : Set E} {p : I → E}

variable {W : Type} {a : I → W} {b : E → W}
  {X Y U V : Finset W} {N : Matrix I E K} {q n : ℕ}

def Gap (a : I → W) (b : E → W) (M : Matrix I E K) (X Y : Finset W) (i : I) (e : E) :=
  M i e ≠ 0 ∧ a i ≠ b e ∧ a i ∉ Y ∧ b e ∉ X

/-- The unused rows avoid the column-block labels encountered, and
the unused columns avoid the row-block labels encountered. -/
inductive Eliminate (a : I → W) (b : E → W) :
    Matrix I E K → Finset W → Finset W → Matrix I E K → Finset W → Finset W → ℕ → Prop
  | stop {M : Matrix I E K} {X Y : Finset W} : (∀ i e, ¬ Gap a b M X Y i e) → Eliminate a b M X Y M X Y 0
  | more {M : Matrix I E K} {X Y : Finset W} {N : Matrix I E K}
      {U V : Finset W} {n : ℕ} {i : I} {e : E} : Gap a b M X Y i e →
      Eliminate a b (reduceAt M i e) (insert (a i) X) (insert (b e) Y) N U V n →
      Eliminate a b M X Y N U V (n+1)

def Respects (M : Matrix I E K) (a : I → W) (b : E → W) :=
  ∀ i e, a i ≠ b e → M i e = 0

variable [Fintype I] [Fintype E]

theorem run (a : I → W) (b : E → W) (M : Matrix I E K) (X Y : Finset W) :
    ∃ N U V n, Eliminate a b M X Y N U V n := by
  induction M using WellFounded.induction (measure (fun A : Matrix I E K ↦ A.rank)).wf
    generalizing X Y with
  | h M ih =>
    by_cases halt : ∀ i e, ¬ Gap a b M X Y i e
    · exact ⟨_,_,_,_,.stop halt⟩
    push Not at halt
    obtain ⟨i,e,h⟩ := halt
    obtain ⟨N,U,V,n,rest⟩ := ih (reduceAt M i e) (reduce_rank h.1)
      (insert (a i) X) (insert (b e) Y)
    exact ⟨N,U,V,n+1,.more h rest⟩

def Room (M : Matrix I E K) (a : I → W) (b : E → W) (X Y : Finset W) (q : ℕ) :=
  ∀ R C, (∀ i ∈ R, a i ∉ Y) → (∀ e ∈ C, b e ∉ X) →
    (∀ i ∈ R, ∀ e ∈ C, a i ≠ b e) → (rect M R C).rank ≤ q

theorem Room.next {i : I} {e : E} (space : Room M a b X Y q) (hit : Gap a b M X Y i e) :
    0 < q ∧ Room (reduceAt M i e) a b (insert (a i) X) (insert (b e) Y) (q-1) := by
  have go (R : Set I) (C : Set E) (hr : ∀ r ∈ R, a r ∉ insert (b e) Y)
      (hc : ∀ j ∈ C, b j ∉ insert (a i) X)
      (miss : ∀ r ∈ R, ∀ j ∈ C, a r ≠ b j) : (rect (reduceAt M i e) R C).rank < q := by
    have old : (rect M (insert i R) (insert e C)).rank ≤ q := by
      apply space
      · rintro _ (rfl|r)
        · exact hit.2.2.1
        exact fun h ↦ hr _ r (Finset.mem_insert_of_mem h)
      · rintro _ (rfl|j)
        · exact hit.2.2.2
        exact fun h ↦ hc _ j (Finset.mem_insert_of_mem h)
      rintro r (rfl|hr') j (rfl|hc')
      · exact hit.2.1
      · exact fun h ↦ hc _ hc' (Finset.mem_insert.mpr (Or.inl h.symm))
      · exact fun h ↦ hr _ hr' (Finset.mem_insert.mpr (Or.inl h))
      exact miss r hr' j hc'
    exact lt_of_le_of_lt (rect_mono _ (Set.subset_insert _ _) (Set.subset_insert _ _))
      ((reduce_rect hit.1 (Set.mem_insert i R) (Set.mem_insert e C)).trans_le old)
  exact ⟨Nat.zero_lt_of_lt (go ∅ ∅ (by simp) (by simp) (by simp)),
    fun R C hr hc miss ↦ Nat.le_sub_one_of_lt (go R C hr hc miss)⟩

namespace Eliminate

variable (h : Eliminate a b M X Y N U V n)
include h

omit [Fintype I] in
theorem stats : (M-N).rank ≤ n ∧ U.card ≤ X.card+n ∧ V.card ≤ Y.card+n ∧
    ∀ i e, ¬ Gap a b N U V i e := by
  induction h with
  | stop done => simp [done]
  | @more M X Y N U V n i e step rest ih =>
    obtain ⟨pr,ha,hb,stop⟩ := ih
    have price := (price_chain M (reduceAt M i e) N).trans
      (Nat.add_le_add (price_reduce _ _ _) pr)
    have := Finset.card_insert_le (a i) X
    have := Finset.card_insert_le (b e) Y
    exact ⟨by omega,by omega,by omega,stop⟩

omit [Fintype I] [Fintype E] in
theorem keep {D : Type} {r : I → D} {c : E → D}
    (valid : Respects M r c) : Respects N r c := by
  induction h with
  | stop _ => exact valid
  | more step _ ih => exact ih (reduce_preserves valid step.1)

theorem few (space : Room M a b X Y q) : n ≤ q := by
  induction h generalizing q with
  | stop _ => exact Nat.zero_le _
  | more step _ ih =>
    obtain ⟨pos,room⟩ := space.next step
    have := ih room
    omega

end Eliminate

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
