import GeneralDeltaIP.Paper6.PackingRows

/-! # A packing vertex uses at most as many columns as vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Matrix Polyhedra IP

variable {n m : ℕ} {G : Stable.Graph (Fin n)} {w : Fin n → ℤ}
    {T : Fin m → Item (Fin n)} {x : Fin m → ℚ}


theorem stiff (h : Vertex (mat T) (intVec ℚ (rhs m w)) x)
    {d : Fin m → ℚ} (zeros : ∀ i, x i = 0 → d i = 0)
    (null : ∀ v, fill T d v = 0) : d = 0 := by
  apply h.2
  intro i tight
  obtain ⟨j,rfl⟩ := (lines n m).e.symm.surjective i
  rw [mat_eval,rhs_eval] at tight
  rw [mat_eval]
  rcases j with j|v|v
  · simpa using zeros j (by simpa [limit] using tight)
  · exact null v
  simp [null]

theorem used (h : Vertex (mat T) (intVec ℚ (rhs m w)) x)
    {j} (hj : x j ≠ 0) : T j ≠ blank := by
  intro bad
  let d := fun i ↦ if i = j then (1 : ℚ) else 0
  have eq : d = 0 := by
    refine stiff h (fun i hi ↦ ite_eq_right (fun e : i = j ↦ hj (e ▸ hi))) ?_
    intro v
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases e : i = j
    · subst i
      simp [bad,blank,Item.visits]
    simp [d,e]
  have z := congrFun eq j
  simp [d] at z

theorem sparse (h : Vertex (mat T) (intVec ℚ (rhs m w)) x) :
    (univ.filter fun j ↦ x j ≠ 0).card ≤ n := by
  let S := univ.filter fun j ↦ x j ≠ 0
  let lift := fun (u : S → ℚ) (j : Fin m) ↦ if a : j ∈ S then u ⟨j,a⟩ else 0
  let F : (S → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun u ↦ fill T (lift u)
      map_add' := by
        intro u v
        funext i
        rw [Pi.add_apply,fill,fill,fill,← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by unfold lift; split_ifs <;> simp
      map_smul' := by
        intro a u
        funext i
        simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,fill,mul_sum]
        exact sum_congr rfl fun j _ ↦ by unfold lift; split_ifs <;> simp }
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro u hu
    have eq : lift u = 0 := by
      refine stiff h (fun i hi ↦ ?_) (fun v ↦ congrFun (LinearMap.mem_ker.mp hu) v)
      simp [lift,S,hi]
    change u = 0
    funext j
    simpa [lift,j.property] using congrFun eq j.val
  simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
