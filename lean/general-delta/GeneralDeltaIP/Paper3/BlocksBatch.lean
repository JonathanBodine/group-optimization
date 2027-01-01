import GeneralDeltaIP.Paper3.BlocksClear

/-!
# Successive tests inside a single group of columns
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

variable {W J : Type} {a : J → I → W} {b : J → E → W}
  {X : Finset J} {N : Matrix I E K} {k : ℕ}

/-- A single group sees every applicable test exactly once. -/
inductive Batch (a : J → I → W) (b : J → E → W) (M : Matrix I E K) :
    Finset J → Matrix I E K → Prop
  | start : Batch a b M ∅ M
  | next {j : J} {X : Finset J} {N L : Matrix I E K} {U V : Finset W} {n : ℕ} :
      j ∉ X → Batch a b M X N → Eliminate (a j) (b j) N ∅ ∅ L U V n →
      Batch a b M (insert j X) (retain L (a j) (b j))

theorem Batch.valid (h : Batch a b M X N) :
    ∀ j ∈ X, Respects N (a j) (b j) := by
  induction h with
  | start => simp
  | next _ _ run ih =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact retain_respects
    exact retain_keep (run.keep (ih _ mem))

theorem cost_mono (k : ℕ) : Monotone (cost k) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [cost]
  omega

variable [Fintype I] [Fintype E]

theorem batch (a : J → I → W) (b : J → E → W) (M : Matrix I E K) (X : Finset J) :
    ∃ N, Batch a b M X N := by
  induction X using Finset.induction_on with
  | empty => exact ⟨M,.start⟩
  | @insert j X fresh ih =>
    obtain ⟨N,past⟩ := ih
    obtain ⟨L,U,V,n,it⟩ := run (a j) (b j) N ∅ ∅
    exact ⟨_,.next fresh past it⟩

theorem Batch.price (h : Batch a b M X N)
    (all : ∀ j ∈ X, Off M (a j) (b j) Set.univ (2*k)) :
    (M-N).rank ≤ cost k X.card := by
  induction h with
  | start => simp [cost]
  | @next j X N L U V n fresh past it ih =>
    have price := ih (fun x hx ↦ all x (Finset.mem_insert_of_mem hx))
    have h' := it.price ((all _ (Finset.mem_insert_self _ _)).edit price)
    rw [Finset.card_insert_of_notMem fresh,cost]
    exact (price_chain M N _).trans ((Nat.add_le_add price h').trans_eq
      (Nat.add_assoc _ _ _).symm)

omit [Fintype I] in
theorem Off.restrict {r : I → W} {c : E → W} {Q D : Set E}
    (h : Off M r c Q k) (sub : D ⊆ Q) :
    Off (rect M Set.univ D) r c Set.univ k := by
  intro R C _ miss
  have eq : rect (rect M Set.univ D) R C = rect M R (C ∩ D) := by
    ext i e
    by_cases he : e ∈ D <;> simp [he]
  rw [eq]
  exact h R _ (fun e he ↦ sub he.2) (fun i hi e he ↦ miss i hi e he.1)

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
