import GeneralDeltaChallenges.FlowEqualityLink
import GeneralDeltaIP.PortRounding.Results

/-! # The symmetric remainder of an assigned minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Matrix Finset
open scoped Classical

variable {V I : Type} (f : I → Dart V)

theorem shows : Displays f (directed f) := by
  refine ⟨le_rfl,?_⟩
  rintro _ _ ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨i,Or.inr ⟨rfl,rfl⟩⟩
  exact ⟨i,Or.inl (by simp [mate])⟩

theorem edge_distinct {x y} (h : Edge (directed f) x y) : x ≠ y := by
  rintro rfl
  rcases h with eq | ⟨i,⟨u,v⟩|⟨u,v⟩⟩
  · obtain ⟨a,b⟩ := x; cases b <;> simp [mate] at eq
  · have e := congrArg Prod.fst v
    exact (f i).diff ((congrArg Prod.fst u.symm).trans e)
  have e := congrArg Prod.fst u
  exact (f i).diff ((congrArg Prod.fst v.symm).trans e)

def Based (A : Finset (State V)) (B : Matrix (State V) (State V) ℂ) : Prop :=
  Bᵀ = -B ∧ ∀ i j, B i j ≠ 0 → i ∈ A ∧ j ∈ A ∧ Edge (directed f) i j

variable [Fintype V]

theorem clean_pairs (S : Finset (State V)) (h : Pairs (Edge (directed f)) S) :
    ∃ B, Based f S B ∧ CleanMinor B S S := by
  obtain ⟨σ,pair⟩ := h
  let order := Fintype.equivFin (State V)
  let c := fun i j ↦ if order i < order j then (1 : ℂ) else -1
  let B := Matrix.of fun i j ↦ if i ∈ S ∧ σ i = j then c i j else 0
  have reverse (i j) (h : i ∈ S ∧ σ i = j) : j ∈ S ∧ σ j = i :=
    h.2 ▸ And.intro (pair i h.1).1 (pair i h.1).2.2
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · ext i j
    by_cases m : i ∈ S ∧ σ i = j
    · have ne := order.injective.ne (edge_distinct f (pair i m.1).2.1)
      rw [m.2] at ne
      rcases lt_or_gt_of_ne ne with a|a
      · simp [B,m,reverse i j m,c,a,a.not_gt]
      simp [B,m,reverse i j m,c,a,a.not_gt]
    have no := mt (reverse j i) m
    simp [B,m,no]
  · intro i j nz
    have h : i ∈ S ∧ σ i = j := by by_contra no; simp [B,no] at nz
    exact ⟨h.1,(reverse _ _ h).1,h.2 ▸ (pair i h.1).2.1⟩
  · intro x out van i
    by_cases hi : i ∈ S
    · have ⟨mem,_,eq⟩ := pair i hi
      have z := van _ mem
      rw [sum_eq_single i] at z
      · by_cases t : order (σ i) < order i <;> simpa [B,mem,eq,c,t] using z
      · intro j _ ne
        simp [B,eq,Ne.symm ne]
      simp [hi]
    exact out i hi

end GroupOptimization.GeneralDeltaIP.Flow.Equality
