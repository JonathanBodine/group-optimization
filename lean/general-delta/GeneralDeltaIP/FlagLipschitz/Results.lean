import GeneralDeltaChallenges.FlagLipschitz
import GeneralDeltaIP.Flags.Counting
import GeneralDeltaIP.Cost.Basic

/-! # Charging a change of regularity to a change of layer dimension

Along a fixed flag the dimensions of the graded spaces sum to the
original dimension. The grade of the intersection lies inside both
grades, so a change of regularity costs at least one dimension in one
of these inclusions. Summing charges gives the two codimensions.
-/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary Module Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

section
variable {K : Type} [Field K] (U : Submodule K (ι → K))

private def remaining (A : Set ι) := U ⊓ LinearMap.ker (restrictCoords K A)

private theorem layer_rank {A B : Set ι} (h : A ⊆ B) :
    finrank K (grade U A B) + finrank K (remaining U B) = finrank K (remaining U A) := by
  have eq : remaining U A ⊓ LinearMap.ker (restrictCoords K (B \ A)) = remaining U B := by
    ext x
    constructor
    · rintro ⟨⟨hx,ha⟩,hd⟩
      refine ⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
      by_cases hi : i.val ∈ A
      · exact congrFun (LinearMap.mem_ker.mp ha) ⟨i.val,hi⟩
      exact congrFun (LinearMap.mem_ker.mp hd) ⟨i.val,i.property,hi⟩
    rintro ⟨hx,hb⟩
    have zero := LinearMap.mem_ker.mp hb
    exact ⟨⟨hx,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i.val,h i.property⟩)⟩,
      LinearMap.mem_ker.mpr (funext fun i ↦ congrFun zero ⟨i.val,i.property.1⟩)⟩
  have rank := finrank_map_add_finrank_inf_ker (remaining U A) (restrictCoords K (B \ A))
  rw [eq] at rank
  exact rank

theorem sum_finrank_grade {F : ℕ → Set ι} {k : ℕ} (hm : Monotone F)
    (h₀ : F 0 = ∅) (hk : F k = Set.univ) :
    ∑ i ∈ range k, finrank K (grade U (F i) (F (i+1))) = finrank K U := by
  have start : remaining U (F 0) = U := by
    rw [h₀,remaining]
    exact inf_eq_left.mpr fun _ _ ↦ LinearMap.mem_ker.mpr
      (funext fun i ↦ (Set.notMem_empty _ i.property).elim)
  have stop : remaining U (F k) = ⊥ := by
    rw [hk]
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    change x = 0
    exact funext fun i ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Set.mem_univ _⟩
  have total (r : ℕ) :
      (∑ i ∈ range r, finrank K (grade U (F i) (F (i+1)))) +
        finrank K (remaining U (F r)) = finrank K U := by
    induction r with
    | zero => rw [start]; simp
    | succ r ih =>
      rw [sum_range_succ,add_assoc,layer_rank U (hm (Nat.le_succ r))]
      exact ih
  have h := total k
  rw [stop,finrank_bot,add_zero] at h
  exact h

end

variable (U V : Submodule (ZMod 2) (ι → ZMod 2))

private theorem charge (A B : Set ι) :
    (if ¬ Regular (grade U A B) then 1 else 0) + 2 * finrank (ZMod 2) (grade (U ⊓ V) A B) ≤
    (if ¬ Regular (grade V A B) then 1 else 0) + finrank (ZMod 2) (grade U A B) +
      finrank (ZMod 2) (grade V A B) := by
  have hu : grade (U ⊓ V) A B ≤ grade U A B :=
    project_mono (inf_le_inf inf_le_left le_rfl) _
  have hv : grade (U ⊓ V) A B ≤ grade V A B :=
    project_mono (inf_le_inf inf_le_right le_rfl) _
  have a := Submodule.finrank_mono hu
  have b := Submodule.finrank_mono hv
  by_cases eq : grade U A B = grade V A B
  · rw [eq] at a ⊢
    omega
  have diff : finrank (ZMod 2) (grade (U ⊓ V) A B) ≠ finrank (ZMod 2) (grade U A B) ∨
      finrank (ZMod 2) (grade (U ⊓ V) A B) ≠ finrank (ZMod 2) (grade V A B) := by
    by_contra! same
    exact eq ((Submodule.eq_of_le_of_finrank_eq hu same.1).symm.trans
      (Submodule.eq_of_le_of_finrank_eq hv same.2))
  split_ifs <;> omega

theorem lipschitz : Lipschitz := by
  intro ι _ U V
  obtain ⟨k,F,hk,hm,h₀,h₁,count⟩ := nonregularity_mem U
  have cost := codimSum_add_twice_finrank_inf U V
  have total := sum_le_sum (s := range k) (fun i _ ↦ charge U V (F i) (F (i+1)))
  simp only [sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id,sum_finrank_grade _ hm h₀ h₁]
    at total
  have other := bad_le V hk hm h₀ h₁
  unfold bad at count other
  omega

end GroupOptimization.GeneralDeltaIP.Flag
