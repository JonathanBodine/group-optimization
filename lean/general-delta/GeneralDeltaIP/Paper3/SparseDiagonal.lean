import GeneralDeltaIP.Paper3.SparseFrame

/-!
# Selecting an invertible table by independent choices
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

section
variable [Fintype I] [AddCommGroup V] [Module K V]

private theorem replace_one (a b : I → V) (i : I)
    (same : ∀ j, j ≠ i → a j = b j)
    (ind : LinearIndependent K (fun j ↦ if j = i then a j - b j else a j)) :
    LinearIndependent K a ∨ LinearIndependent K b := by
  let d := fun j ↦ if j = i then a j - b j else a j
  have relation (v : I → V) (off : ∀ j, j ≠ i → v j = a j)
      (dep : ¬ LinearIndependent K v) :
      ∃ c : I → K, c i = 1 ∧ ∑ j, c j • v j = 0 := by
    obtain ⟨c,zero,j,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
    have ci : c i ≠ 0 := by
      intro ci
      have van : ∑ k, c k • d k = 0 := by
        refine Eq.trans (sum_congr rfl ?_) zero
        intro k _
        by_cases h : k = i
        · simp [h,ci]
        simp [d,h,off k h]
      exact nz (Fintype.linearIndependent_iff.mp ind c van j)
    refine ⟨fun k ↦ (c i)⁻¹ * c k,inv_mul_cancel₀ ci,?_⟩
    simp_rw [mul_smul]
    rw [← Finset.smul_sum,zero,smul_zero]
  by_contra! fail
  obtain ⟨c,ci,ca⟩ := relation a (fun _ _ ↦ rfl) fail.1
  obtain ⟨e,ei,eb⟩ := relation b (fun j h ↦ (same j h).symm) fail.2
  let r := fun j ↦ if j = i then (1 : K) else c j - e j
  have van : ∑ j, r j • d j = 0 := by
    calc
      _ = ∑ j, (c j • a j - e j • b j) := by
        refine sum_congr rfl fun j _ ↦ ?_
        by_cases h : j = i
        · simp [r,d,h,ci,ei]
        simp [r,d,h,sub_smul,same j h]
      _ = 0 := by rw [sum_sub_distrib,ca,eb,sub_zero]
  have := Fintype.linearIndependent_iff.mp ind r van i
  simp [r] at this

theorem alternatives (u v : I → V) (ind : LinearIndependent K (fun i ↦ u i - v i)) :
    ∃ b : I → Bool, LinearIndependent K (fun i ↦ if b i then u i else v i) := by
  let mixed (S : Finset I) (b : I → Bool) :=
    fun i ↦ if i ∈ S then (if b i then u i else v i) else u i - v i
  have choose (S : Finset I) : ∃ b, LinearIndependent K (mixed S b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ false,by simpa [mixed] using ind⟩
    | @insert i S fresh ih =>
      obtain ⟨b,hb⟩ := ih
      let a := update b i true
      let c := update b i false
      have same (j) (ne : j ≠ i) : mixed (insert i S) a j = mixed (insert i S) c j := by
        simp [mixed,a,c,ne]
      have eq : (fun j ↦ if j = i then mixed (insert i S) a j - mixed (insert i S) c j
          else mixed (insert i S) a j) = mixed S b := by
        funext j
        by_cases ne : j = i
        · simp [ne,mixed,a,c,fresh]
        simp [ne,mixed,a]
      rcases replace_one _ _ i same (eq.symm ▸ hb) with ha|hc
      · exact ⟨a,ha⟩
      exact ⟨c,hc⟩
  obtain ⟨b,hb⟩ := choose univ
  exact ⟨b,by simpa [mixed] using hb⟩


end

def Flip (X : Bool → I → I → K) :=
  ∀ i j, X true i j ≠ X false i j ↔ i = j

theorem diagonal [Fintype I] {X : Bool → I → I → K} (flip : Flip X) :
    ∃ b : I → Bool, Surjective (readings (fun i ↦ X (b i) i)) := by
  have units : LinearIndependent K (fun i ↦ X true i - X false i) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c zero i
    have row := congrFun zero i
    rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)] at row
    · change c i * (X true i i - X false i i) = 0 at row
      exact (mul_eq_zero.mp row).resolve_right (sub_ne_zero.mpr ((flip i i).mpr rfl))
    intro j _ ne
    have eq := not_ne_iff.mp (mt (flip j i).mp ne)
    simp [eq]
  obtain ⟨b,ind⟩ := alternatives _ _ units
  let M : Matrix I I K := Matrix.of fun i ↦ X (b i) i
  have indep : LinearIndependent K M.row := by
    have same : M.row = (fun i ↦ if b i then X true i else X false i) := by
      funext i
      change X (b i) i = _
      cases b i <;> rfl
    rwa [same]
  have reg : IsUnit M := Matrix.vecMul_injective_iff_isUnit.mp
    (Matrix.vecMul_injective_iff.mpr indep)
  exact ⟨b,LinearMap.surjective_of_injective (f := M.mulVecLin)
    (Matrix.mulVec_injective_iff_isUnit.mpr reg)⟩

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
