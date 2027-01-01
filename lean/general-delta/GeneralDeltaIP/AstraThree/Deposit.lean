import GeneralDeltaIP.AstraThree.Flatten
import GeneralDeltaIP.AstraSystems.Atoms

/-! # Theorem 11.3. Lift a primitive dependency through block restriction. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

variable {n : ℕ} (F : Frame n)

open PortSign

def pad (b) (x : Fin (width F b) → ℚ) := Function.extend (col F b) x 0

theorem inside (b x i) : pad F b x (col F b i) = x i :=
  (col F b).injective.extend_apply x 0 i

theorem outside (b x j) (out : j ∉ F.S b) : pad F b x j = 0 :=
  Function.extend_apply' (f := ⇑(col F b)) x (0 : Fin n → ℚ) j (by rintro ⟨l,rfl⟩; exact out (col_mem F b l))

theorem local_dot (b x) (v : Fin n → ℚ) :
    v ⬝ᵥ pad F b x = (v ∘ col F b) ⬝ᵥ x := by
  symm
  apply Fintype.sum_of_injective _ (col F b).injective
  · intro i hi
    rw [pad,Function.extend_apply' _ _ i hi,Pi.zero_apply,mul_zero]
  intro i
  rw [inside]; rfl

theorem lift_ker {b x} (h : x ∈ dependencies (overQ (block F b).M)) :
    pad F b x ∈ dependencies (overQ F.M) := by
  have span : Greedy.span (matrix F) (Greedy.basis (matrix F) (first F)) ≤
       dual (Submodule.span ℚ {pad F b x}) := by
    apply Greedy.span_le
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp ((Greedy.basis_spec _ _).1 hi)
    rw [matrix_left,mem_dual]
    intro y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_dotProduct,dotProduct_comm,local_dot]
    suffices (overQ F.M k ∘ col F b) ⬝ᵥ x = 0 by rw [this,smul_zero]
    by_cases active : ∃ j ∈ F.S b, F.M k j ≠ 0
    · have hk : k ∈ rows F b :=
        mem_filter.mpr ⟨mem_univ _,(Greedy.extend_spec _ _).1 hi,active⟩
      obtain ⟨l,rfl⟩ := (show k ∈ Set.range (pr F b) by rw [pr,range_orderEmbOfFin];exact hk)
      have hx : overQ (block F b).M *ᵥ x = 0 := h
      exact congrFun hx l
    push Not at active
    exact sum_eq_zero fun j _ ↦ by simp [overQ,active _ (col_mem F b j)]
  change overQ F.M *ᵥ _ = 0
  ext i
  exact (dotProduct_comm _ _).trans
    (mem_dual.mp (span (spans_private F i)) _ (Submodule.subset_span (Set.mem_singleton _)))

theorem lift_atom {b x} (h : atom (dependencies (overQ (block F b).M)) x) :
    atom (dependencies (overQ F.M)) (pad F b x) := by
  refine ⟨lift_ker F h.1,fun t ↦ h.2.1 (funext fun i ↦
    (inside F b x i).symm.trans (congrFun t _)),?_⟩
  intro y hy sub
  have loc (j) (out : j ∉ F.S b) : y j = 0 :=
    by_contra fun nz ↦ sub nz (outside F b x j out)
  let z := y ∘ col F b
  have pz : pad F b z = y := by
    ext j
    by_cases hj : j ∈ F.S b
    · obtain ⟨k,rfl⟩ := (show j ∈ Set.range (col F b) by rw [col,range_orderEmbOfFin];exact hj)
      exact inside F b z k
    rw [outside _ _ _ _ hj,loc _ hj]
  have hz : z ∈ dependencies (overQ (block F b).M) := by
    have m : overQ F.M *ᵥ y = 0 := hy
    change overQ (block F b).M *ᵥ z = 0
    ext i
    exact (local_dot F b z (overQ F.M (pr F b i))).symm.trans (by rw [pz]; exact congrFun m _)
  obtain ⟨a,e⟩ := h.2.2 z hz fun i hi he ↦ sub (show y (col F b i) ≠ 0 from hi)
    ((inside F b x i).trans he)
  refine ⟨a,?_⟩
  ext j
  by_cases hj : j ∈ F.S b
  · obtain ⟨k,rfl⟩ := (show j ∈ Set.range (col F b) by rw [col,range_orderEmbOfFin];exact hj)
    rw [Pi.smul_apply,inside]
    exact congrFun e k
  rw [loc j hj,Pi.smul_apply,outside _ _ _ _ hj,smul_zero]

end GroupOptimization.GeneralDeltaIP.Astra.Three
