import GeneralDeltaIP.Paper3.BlocksEliminate

/-!
# Clearing the remaining off-block entries at the exact quadratic cost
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
  {U V : Finset W} {N : Matrix I E K} {q n : ℕ}

def retain (N : Matrix I E K) (a : I → W) (b : E → W) :=
  Matrix.of fun i e ↦ if a i = b e then N i e else 0

theorem retain_respects : Respects (retain N a b) a b := by
  intro i e ne
  simp [retain,ne]

theorem retain_keep {D : Type} {r : I → D} {c : E → D}
    (h : Respects N r c) : Respects (retain N a b) r c := by
  intro i e ne
  simp [retain,h i e ne]

variable [Fintype E]

theorem rank_sum (J : Finset W) (B : W → Matrix I E K) (r : ℕ)
    (all : ∀ w ∈ J, (B w).rank ≤ r) : (∑ w ∈ J, B w).rank ≤ J.card * r := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert w J hw ih =>
    rw [Finset.sum_insert hw,Finset.card_insert_of_notMem hw,Nat.succ_mul,Nat.add_comm]
    exact (rank_add _ _).trans (Nat.add_le_add (all _ (Finset.mem_insert_self _ _))
      (ih (fun j hj ↦ all j (Finset.mem_insert_of_mem hj))))

theorem isolated (x : W) (s : Finset W) (v : W → K)
    (off : ∀ y ∈ s, y ≠ x → v y = 0) :
    ∑ y ∈ s, v y = if x ∈ s then v x else 0 := by
  split
  · next h => exact Finset.sum_eq_single_of_mem _ h off
  next h => exact Finset.sum_eq_zero (fun y hy ↦ off y hy (fun eq ↦ h (eq ▸ hy)))

theorem clear (off : Off N a b Set.univ q) (stop : ∀ i e, ¬ Gap a b N U V i e) :
    (N - retain N a b).rank ≤ V.card*q + U.card*q := by
  let A (w : W) := rect N {i | a i = w} {e | b e ≠ w}
  let B (w : W) := rect N {i | a i ≠ w ∧ a i ∉ V} {e | b e = w}
  have left (w) (_ : w ∈ V) : (A w).rank ≤ q :=
    off _ _ (Set.subset_univ _) fun i hi e he eq ↦ he (eq.symm.trans hi)
  have right (w) (_ : w ∈ U) : (B w).rank ≤ q :=
    off _ _ (Set.subset_univ _) fun i hi e he eq ↦ hi.1 (eq.trans he)
  have eq : N - retain N a b = ∑ w ∈ V, A w + ∑ w ∈ U, B w := by
    ext i e
    rw [Matrix.add_apply,Matrix.sum_apply, Matrix.sum_apply,
      isolated (a i),isolated (b e)]
    · by_cases same : a i = b e
      · simp [A,B,retain,same]
      have h1 : b e ≠ a i := Ne.symm same
      by_cases hr : a i ∈ V
      · simp [A,B,retain,same,h1,hr]
      by_cases hc : b e ∈ U
      · simp [A,B,retain,same,hr,hc]
      have zero : N i e = 0 := by_contra fun ne ↦ stop i e ⟨ne,same,hr,hc⟩
      simp [A,B,retain,zero]
    · intro w _ he
      simp [B,he.symm]
    intro w _ hi
    simp [A,hi.symm]
  rw [eq]
  exact (rank_add _ _).trans (Nat.add_le_add (rank_sum _ _ _ left) (rank_sum _ _ _ right))

variable [Fintype I]

theorem Eliminate.price (h : Eliminate a b M ∅ ∅ N U V n) (off : Off M a b Set.univ q) :
    (M - retain N a b).rank ≤ q + 4*q^2 := by
  obtain ⟨ed,u,v,stop⟩ := h.stats
  have count := h.few (q := q) (fun R C _ _ miss ↦ off R C (Set.subset_univ _) miss)
  simp only [Finset.card_empty,zero_add] at u v
  have off' := off.edit (ed.trans count)
  refine (price_chain M N _).trans
    (Nat.add_le_add (ed.trans count) ((clear off' stop).trans ?_))
  have hu := u.trans count
  have hv := v.trans count
  calc
    _ ≤ q * (q+q) + q * (q+q) := Nat.add_le_add (Nat.mul_le_mul_right _ hv)
      (Nat.mul_le_mul_right _ hu)
    _ = _ := by ring

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
