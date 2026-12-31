import GeneralDeltaIP.WordQuota.Correction

/-! # Realizing rounded type counts in a partition

Select the given count within each type independently. The type map
is injective on the nonzero corrections, so the resulting signed union
contains at most one part per type.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

theorem quota {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Fin m → ι) (a : ι → ℕ) (θ ε : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) (hε : 0 < ε)
    (ha : ∀ t, a t ≤ (univ.filter (fun i ↦ g i = t)).card)
    (he : ∀ t, |θ * ((univ.filter (fun i ↦ g i = t)).card : ℝ) - a t| ≤ ε) :
    ∃ (A : Finset (Fin m)) (s : Fin m → ℤ) (b : Fin m → ℝ),
      (∀ i, (i ∈ A → -1 ≤ s i ∧ s i ≤ 0) ∧ (i ∉ A → 0 ≤ s i ∧ s i ≤ 1)) ∧
      (univ.filter (fun i ↦ s i ≠ 0)).card ≤ Fintype.card ι ∧
      (∀ i, 0 ≤ b i ∧ b i ≤ ε) ∧
      (∀ t, (A.filter (fun i ↦ g i = t)).card = a t) ∧
      ∀ t, ∑ i ∈ univ.filter (fun i ↦ g i = t), b i * (s i : ℝ) =
        θ * ((univ.filter (fun i ↦ g i = t)).card : ℝ) - a t := by
  let U := fun t ↦ univ.filter (fun i ↦ g i = t)
  choose S sub count using fun t ↦ exists_subset_card_eq (ha t)
  let A := univ.filter (fun i ↦ i ∈ S (g i))
  have mem (i) : i ∈ A ↔ i ∈ S (g i) := by simp [A]
  have parts (t) : A.filter (fun i ↦ g i = t) = S t := by
    ext i
    rw [mem_filter,mem]
    exact ⟨fun ⟨hi,h⟩ ↦ h ▸ hi,fun hi ↦ by
      have h := (mem_filter.mp (sub t hi)).2
      exact ⟨by rwa [h],h⟩⟩
  choose σ w signs unique bounds total using fun t ↦
    WordQuota.correction (U t) (S t) (sub t) hθ hθ' hε (by rw [count]) (he t)
  let s := fun i ↦ σ (g i) i
  let b := fun i ↦ if s i = 0 then 0 else w (g i)
  refine ⟨A,s,b,?_,?_,?_,fun t ↦ by rw [parts,count],?_⟩
  · intro i
    rw [mem]
    exact signs (g i) i
  · rw [← card_univ]
    refine card_le_card_of_injOn g (fun _ _ ↦ mem_univ _) ?_
    intro i hi j hj h
    have vi : σ (g i) i ≠ 0 := (mem_filter.mp hi).2
    have vj : σ (g j) j ≠ 0 := (mem_filter.mp hj).2
    rw [h] at vi
    exact unique (g j) i j vi vj
  · intro i
    unfold b
    split
    · exact ⟨le_rfl,hε.le⟩
    exact bounds (g i)
  intro t
  refine Eq.trans (sum_congr rfl ?_) (total t)
  intro i hi
  have h := (mem_filter.mp hi).2
  simp only [b,s,h]
  split
  · next hz => simp [hz]
  rfl

end GroupOptimization.GeneralDeltaIP.Gain
