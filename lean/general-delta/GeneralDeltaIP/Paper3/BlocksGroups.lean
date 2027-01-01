import GeneralDeltaIP.Paper3.BlocksBatch

/-!
# Group columns by applicability, then restore the identity columns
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

variable {W J : Type} [Fintype J] [Fintype E] {Q : J → Set E}
  {t : J → E → W} {N : Matrix I E K} {k : ℕ}

def pattern (Q : J → Set E) (e : E) := Finset.univ.filter fun j ↦ e ∈ Q j
def patterns (Q : J → Set E) := Finset.univ.image (pattern Q)
def groupAt (Q : J → Set E) (X : Finset J) := {e | pattern Q e = X}

theorem hits (Q : J → Set E) (e : E) : pattern Q e ∈ patterns Q :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

omit [Fintype E] in
theorem pattern_mem {e : E} {j : J} : j ∈ pattern Q e ↔ e ∈ Q j := by simp [pattern]

theorem pattern_cost (Q : J → Set E) :
    (patterns Q).card ≤ min (Fintype.card E) (2^Fintype.card J) := by
  apply le_min
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ])
  simpa using Finset.card_le_univ (patterns Q)

def assemble (M : Matrix I E K) (p : I → E) (Q : J → Set E)
    (F : Finset J → Matrix I E K) :=
  Matrix.of fun i e ↦ if e ∈ Set.range p then M i e else F (pattern Q e) i e

def Groups (M : Matrix I E K) (p : I → E) (Q : J → Set E) (t : J → E → W)
    (N : Matrix I E K) : Prop :=
  ∃ F, (∀ X ∈ patterns Q, Batch (fun j i ↦ t j (p i)) t
    (rect M Set.univ (groupAt Q X)) X (F X)) ∧ N = assemble M p Q F

theorem Groups.identity (h : Groups M p Q t N) (id : Identity M p) : Identity N p := by
  obtain ⟨F,_,rfl⟩ := h
  intro i
  refine Eq.trans ?_ (id i)
  ext r
  simp [assemble]

theorem Groups.valid (h : Groups M p Q t N) (id : Identity M p) :
    ∀ j i, ∀ e ∈ Q j, t j (p i) ≠ t j e → N i e = 0 := by
  obtain ⟨F,all,rfl⟩ := h
  intro j i e he miss
  by_cases h : e ∈ Set.range p
  · obtain ⟨u,rfl⟩ := h
    have ne : i ≠ u := fun eq ↦ miss (by rw [eq])
    have zero : M i (p u) = 0 := by
      change M.col (p u) i = 0
      rw [id,Pi.single_eq_of_ne ne]
    simp [assemble,zero]
  simp only [assemble,of_apply,ite_eq_right h]
  exact (all _ (hits Q e)).valid j (pattern_mem.mpr he) _ _ miss

variable [Fintype I]

theorem groups (M : Matrix I E K) (p : I → E) (Q : J → Set E) (t : J → E → W) :
    ∃ N, Groups M p Q t N := by
  choose F h using fun X ↦ batch (fun j i ↦ t j (p i)) t
    (rect M Set.univ (groupAt Q X)) X
  exact ⟨_,F,fun X _ ↦ h X,rfl⟩

theorem Groups.price (h : Groups M p Q t N)
    (bounds : ∀ j, Off M (fun i ↦ t j (p i)) (t j) (Q j) (2*k)) :
    (M-N).rank ≤ 2^Fintype.card J * cost k (Fintype.card J) := by
  obtain ⟨F,all,rfl⟩ := h
  let Δ := fun X ↦ rect (rect M Set.univ (groupAt Q X) - F X) Set.univ
    (groupAt Q X \ Set.range p)
  have few (X) (hx : X ∈ patterns Q) : (Δ X).rank ≤ cost k (Fintype.card J) := by
    refine (rect_rank _ _ _).trans (le_trans ((all X hx).price (k := k) ?_)
      (cost_mono _ (Finset.card_le_univ _)))
    intro j hj
    apply (bounds j).restrict
    exact fun e he ↦ pattern_mem.mp (by rw [show pattern Q e = X from he]; exact hj)
  have eq : M - assemble M p Q F = ∑ X ∈ patterns Q, Δ X := by
    ext i e
    rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem (pattern Q e) (hits Q e)]
    · by_cases he : e ∈ Set.range p <;> simp [assemble,Δ,groupAt,he,-Set.mem_range]
    intro X _ ne
    simp [Δ,groupAt,Ne.symm ne]
  rw [eq]
  exact (rank_sum _ _ _ few).trans
    (Nat.mul_le_mul_right _ ((pattern_cost Q).trans (min_le_right _ _)))

end Test

end GroupOptimization.GeneralDeltaIP.Paper.S3
